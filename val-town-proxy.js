// ============================================================
// 玉国金融 后端 API 代理（Hostless / Node.js 版）
// 功能：接收前端请求 → 转发SQL到Turso → 返回结果
// 由 server.mjs 统一监听端口并按路径分发到主代理 / 游戏代理 / 忘记密码代理
// ============================================================

import {
  SECURITY_HEADERS, corsHeaders, timingSafeEqual, pbkdf2Hash, pbkdf2Verify,
  isRateLimited, isValidUsername,
  issueActionToken, verifyActionEnvelope, sha256Hex,
} from "./security/core.js";
import { codeEmailHtml, codeEmailText } from "./email-templates.js";
import {
  hashPassword as hashPasswordCloud,
  verifyPassword as verifyPasswordCloud,
} from "./security/passwords.js";

// ========== 访问控制配置（全部由后端决定；前端只负责展示结果） ==========
function parseCsvEnv(name, fallback, upper) {
  const raw = process.env[name];
  if (raw === undefined) return (fallback || []).slice();
  let list = String(raw || "").split(",").map(function (x) { return x.trim(); }).filter(Boolean);
  if (upper) list = list.map(function (x) { return x.toUpperCase(); });
  return list;
}
function accessConfig() {
  return {
    maintenance: String(process.env.SITE_MAINTENANCE || "") === "1",
    hardBlockedCountries: parseCsvEnv("BLOCKED_COUNTRIES", [], true),
    regionRestrictedCountries: parseCsvEnv("REGION_RESTRICTED_COUNTRIES", ["CN"], true),
    whitelistEnabled: String(process.env.WHITELIST_ENABLED || "") === "1",
    staticBlacklist: parseCsvEnv("STATIC_BLACKLIST", [], false),
    staticWhitelist: parseCsvEnv("STATIC_WHITELIST", [], false),
  };
}
function parseCookieHeader(header) {
  const out = {};
  const raw = String(header || "");
  if (!raw) return out;
  raw.split(";").forEach(function (part) {
    const i = part.indexOf("=");
    if (i <= 0) return;
    const k = part.slice(0, i).trim();
    let v = part.slice(i + 1).trim();
    if (!k) return;
    try { v = decodeURIComponent(v); } catch (e) {}
    out[k] = v;
  });
  return out;
}

let _negativePointsFixed = false;
let _mailDiagReady = false;
let _registerSchemaReady = false;
let _turnstileWarned = false;
let _turnstileSecretInvalid = false;
const _GEO_CACHE = new Map(); // ip -> { cc, t }，减少地区查询外呼次数
let _schemaEnsurePromise = null; // 表结构自愈只跑一次（此前每个请求都要串行等 13 次 Turso 往返）

// ========== 基础限流（实例内存，防脚本高频刷接口/暴力破解） ==========
const _IP_BUCKETS = new Map();   // ip -> { start, count }
const _LOGIN_FAILS = new Map();  // ip|username -> { first, count }
const RATE_WINDOW_MS = 60 * 1000;
const RATE_MAX_PER_WINDOW = 300; // 单 IP 每分钟 300 次（前端轮询远低于此值）
const LOGIN_FAIL_WINDOW_MS = 15 * 60 * 1000;
const LOGIN_FAIL_MAX = 8;

function clientIpOf(req) {
  const h = req.headers || {};
  let ip = h.get("cf-connecting-ip") || h.get("x-real-ip") || h.get("x-forwarded-for") || "";
  if (ip.indexOf(",") > -1) ip = ip.split(",")[0].trim();
  return ip || "unknown";
}

// 解析请求来源国家码：优先平台注入头，再用公共 IP 库兜底（10 分钟内存缓存）
async function resolveCountryCode(req) {
  const gh = req.headers || {};
  let cc = String(
    gh.get("cf-ipcountry") || gh.get("x-vercel-ip-country") || gh.get("x-country-code") || ""
  ).toUpperCase();
  if (cc === "XX" || cc === "T1") cc = "";
  const gip = clientIpOf(req);
  const cachedGeo = _GEO_CACHE.get(gip);
  if (!cc && cachedGeo && Date.now() - cachedGeo.t < 10 * 60 * 1000) cc = cachedGeo.cc;
  const isPrivate = !gip || gip === "unknown" || /^(10\.|127\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.|169\.254\.|::1|fc|fd)/i.test(gip);
  if (!cc && !isPrivate) {
    const makeSig = function () {
      return (typeof AbortSignal !== "undefined" && AbortSignal.timeout)
        ? AbortSignal.timeout(3000) : undefined;
    };
    try {
      const gr = await fetch("https://api.country.is/" + encodeURIComponent(gip), { signal: makeSig() });
      const gd = await gr.json().catch(function () { return {}; });
      cc = String(gd.country || "").toUpperCase();
    } catch (e) {}
    if (!cc) {
      try {
        const gr2 = await fetch("https://ipapi.co/" + encodeURIComponent(gip) + "/country/", { signal: makeSig() });
        const gt = String(await gr2.text()).trim().toUpperCase();
        if (/^[A-Z]{2}$/.test(gt)) cc = gt;
      } catch (e) {}
    }
    if (cc) {
      if (_GEO_CACHE.size > 5000) _GEO_CACHE.clear();
      _GEO_CACHE.set(gip, { cc: cc, t: Date.now() });
    }
  }
  return cc || "UNKNOWN";
}

function rateLimited(ip) {
  const now = Date.now();
  const rec = _IP_BUCKETS.get(ip);
  if (!rec || now - rec.start > RATE_WINDOW_MS) {
    _IP_BUCKETS.set(ip, { start: now, count: 1 });
    if (_IP_BUCKETS.size > 10000) _IP_BUCKETS.clear();
    return false;
  }
  rec.count++;
  return rec.count > RATE_MAX_PER_WINDOW;
}

function loginBlocked(key, max) {
  const rec = _LOGIN_FAILS.get(key);
  if (!rec) return false;
  if (Date.now() - rec.first > LOGIN_FAIL_WINDOW_MS) { _LOGIN_FAILS.delete(key); return false; }
  return rec.count >= Number(max || LOGIN_FAIL_MAX);
}

function noteLoginFail(key) {
  const now = Date.now();
  const rec = _LOGIN_FAILS.get(key);
  if (!rec || now - rec.first > LOGIN_FAIL_WINDOW_MS) _LOGIN_FAILS.set(key, { first: now, count: 1 });
  else rec.count++;
  if (_LOGIN_FAILS.size > 10000) _LOGIN_FAILS.clear();
  return _LOGIN_FAILS.get(key) ? _LOGIN_FAILS.get(key).count : 1;
}

function clearLoginFail(key) { _LOGIN_FAILS.delete(key); }


export default async function (req) {
  // ========== HTTP 代理 ==========

  // 无 www 与带 www 都要收录：用户直接访问裸域名时 Origin 不带 www，
  // 漏配会导致整站接口被 CORS 拦掉（表现为「页面能开、数据全空」）。
  const ALLOW_ORIGINS = ["https://www.yuguojinrong.cc.cd", "https://yuguojinrong.cc.cd", "https://yuguo-yg-bit.github.io", "https://yuguoygbit.github.io"];
  const TURSO_API = process.env.TURSO_API_URL;
  const TURSO_TOKEN = process.env.TURSO_RW_TOKEN;
  const Github_TOKEN = process.env.GitHub_API_TOKEN;
  const MAILTRAP_TOKEN = process.env.MAILTRAP_TOKEN;

  // 严格 CORS：未命中白名单【不下发】Access-Control-Allow-Origin。
  // 原实现回退到 ALLOW_ORIGINS[0]，等于给任意第三方站点开了“可读取接口返回”的口子。
  function getCorsHeaders(origin) {
    return corsHeaders(origin, ALLOW_ORIGINS);
  }

  // return_url 只允许精确匹配白名单 origin，防止开放重定向把 token 送到攻击者域名
  function safeReturnUrl(raw) {
    try {
      const u = new URL(String(raw || ""));
      if (ALLOW_ORIGINS.includes(u.origin)) return u.origin;
    } catch (e) {}
    return ALLOW_ORIGINS[0];
  }

  function baseResponseHeaders(extraHeaders) {
    const origin = req.headers.get("origin") || "";
    const headers = {
      ...SECURITY_HEADERS,
      ...getCorsHeaders(origin),
      "Content-Type": "application/json",
      "X-Content-Type-Options": "nosniff",
      "X-Frame-Options": "DENY",
      "Referrer-Policy": "no-referrer",
      "Permissions-Policy": "geolocation=(), camera=(), microphone=()",
      "Content-Security-Policy": "default-src 'none'; frame-ancestors 'none'",
      "Cache-Control": "no-store",
    };
    if (extraHeaders) Object.assign(headers, extraHeaders);
    return headers;
  }

  function jsonResponse(data, status = 200, extraHeaders) {
    return new Response(JSON.stringify(data), {
      status,
      headers: baseResponseHeaders(extraHeaders),
    });
  }

  // ========== HttpOnly 会话 Cookie（跨站 API 域名） ==========
  function isHttpsRequest() {
    try { return new URL(req.url).protocol === "https:"; } catch (e) { return true; }
  }
  function sessionCookieName(role) {
    const https = isHttpsRequest();
    if (role === "admin") return https ? "__Host-jit_admin_sid" : "jit_admin_sid";
    return https ? "__Host-jit_sid" : "jit_sid";
  }
  function sessionCookieHeader(role, token, maxAgeSec) {
    const https = isHttpsRequest();
    const maxAge = Number(maxAgeSec || 7 * 24 * 3600);
    return sessionCookieName(role) + "=" + encodeURIComponent(String(token || "")) +
      "; Path=/; HttpOnly; " + (https ? "SameSite=None; Secure; " : "SameSite=Lax; ") + "Max-Age=" + maxAge;
  }
  function clearSessionCookieHeader(role) {
    const https = isHttpsRequest();
    return sessionCookieName(role) + "=; Path=/; HttpOnly; " +
      (https ? "SameSite=None; Secure; " : "SameSite=Lax; ") + "Max-Age=0";
  }
  function requestCookies() {
    return parseCookieHeader(req.headers.get("cookie") || "");
  }

  // ========== ETag 条件缓存（只读接口） ==========
  // 仅在签名校验、身份与对象级授权全部通过后调用；ETag 作用域包含用户/角色，
  // 命中 If-None-Match 时返回 304（无 body），客户端复用本地缓存。
  async function etagResponse(data, scope) {
    const body = JSON.stringify(data);
    const digest = (await sha256Hex(String(scope || "") + "|" + body)).slice(0, 24);
    const etag = '"' + digest + '"';
    const inmRaw = String(req.headers.get("if-none-match") || "");
    const matched = inmRaw.split(",").some(function (part) {
      let v = part.trim();
      if (v.indexOf("W/") === 0) v = v.slice(2).trim();
      return v === etag;
    });
    const headers = baseResponseHeaders({
      "ETag": etag,
      "Cache-Control": "private, no-cache",
    });
    if (matched) {
      delete headers["Content-Type"];
      return new Response(null, { status: 304, headers });
    }
    return new Response(body, { status: 200, headers });
  }

  // ========== Cloudflare Turnstile 服务端校验 ==========
  // 密钥只从环境变量读取，绝不写进前端或仓库
  const TURNSTILE_SECRET = String(process.env.TURNSTILE_SECRET || "").trim().replace(/^["']|["']$/g, "");
  const TURNSTILE_ENFORCE = String(process.env.TURNSTILE_ENFORCE || "") === "1";
  const TURNSTILE_VERIFY_URL = "https://challenges.cloudflare.com/turnstile/v0/siteverify";
  async function verifyTurnstile(token, ip) {
    // 没配 TURNSTILE_SECRET 视为「未启用」：放行并在审计里留痕。
    // 之前无条件 fail-closed，导致新环境一部署就全站无法登录/注册（部署可用性问题）。
    // 配好密钥即自动强制校验；如需在未配密钥时也强制拒绝，设 TURNSTILE_ENFORCE=1。
    if (!TURNSTILE_SECRET || _turnstileSecretInvalid) {
      if (TURNSTILE_ENFORCE && !_turnstileSecretInvalid) return { ok: false, error: "服务端未完成人机验证配置，已拒绝请求" };
      if (!_turnstileWarned) {
        _turnstileWarned = true;
        // 注意：logAudit 定义在下方 try 块内，此处不可见，用运行日志留痕即可
        try { console.warn("[turnstile] TURNSTILE_SECRET 未配置或无效，已跳过人机验证"); } catch (e) {}
      }
      return { ok: true, skipped: true, misconfigured: _turnstileSecretInvalid };
    }
    if (!token) return { ok: false, error: "请先完成人机验证" };
    try {
      const form = new URLSearchParams();
      form.append("secret", TURNSTILE_SECRET);
      form.append("response", String(token));
      if (ip && ip !== "unknown") form.append("remoteip", ip);
      const r = await fetch(TURNSTILE_VERIFY_URL, { method: "POST", body: form });
      const d = await r.json().catch(function () { return {}; });
      if (d.success) return { ok: true };
      const codes = Array.isArray(d["error-codes"]) ? d["error-codes"].join(",") : "";
      // 密钥本身配错（把 Site Key 当 Secret Key、带引号/空格、密钥已删除）时，
      // 前端永远不可能通过校验：此时放行并告警，避免全站登录/注册陷入死循环。
      if (/invalid-input-secret|missing-input-secret/.test(codes)) {
        _turnstileSecretInvalid = true;
        _turnstileWarned = true;
        try { console.error("[turnstile] TURNSTILE_SECRET 无效（" + codes + "），已临时跳过人机验证。请到 Cloudflare 控制台复制正确的 Secret Key 并更新 Hostless 环境变量。"); } catch (e) {}
        return { ok: true, skipped: true, misconfigured: true };
      }
      return { ok: false, error: "人机验证未通过" + (codes ? "（" + codes + "）" : ""), codes: codes };
    } catch (e) {
      // 与「校验不通过」区分：网络/服务故障返回 503，避免误报为密码错误或人机失败
      return { ok: false, error: "人机验证服务暂不可用，请稍后重试", unavailable: true };
    }
  }

  if (req.method === "OPTIONS") {
    const origin = req.headers.get("origin") || "";
    const ch = getCorsHeaders(origin);
    return new Response(null, { status: 204, headers: ch });
  }

  const url = new URL(req.url);
  const path = url.pathname;

  // 全局限流：同一 IP 每分钟超过 300 次直接拒绝（防脚本高频刷接口）
  const _reqIp = clientIpOf(req);
  if (rateLimited(_reqIp)) {
    return new Response(JSON.stringify({ error: "请求过于频繁，请稍后再试" }), {
      status: 429,
      headers: { ...getCorsHeaders(req.headers.get("origin") || ""), "Content-Type": "application/json", "Retry-After": "60" },
    });
  }

  try {
    // ========== 工具：把 Turso 带类型格式转成纯值 ==========
    function unwrapTurso(cols, rows) {
      const columns = (cols || []).map(function(c) { return c.name || c; });
      const unwrappedRows = (rows || []).map(function(row) {
        return row.map(function(cell) {
          if (cell !== null && typeof cell === "object" && "value" in cell) return cell.value;
          return cell;
        });
      });
      return { columns, rows: unwrappedRows };
    }

    // ========== 请求体解析 + 动作令牌/请求签名验证 ==========
    // 所有业务请求收到的是：{ action, token, userHash, sign, payload }
    // 校验通过后把 payload 作为后续业务 body，身份完全取自签名的 token。
    let _jsonBody = null;
    let _bodyParsed = false;
    let _verifiedAction = null;
    async function bodyJson() {
      if (_bodyParsed) return _jsonBody;
      _bodyParsed = true;
      const ct = String(req.headers.get("content-type") || "");
      if (req.method === "POST" && ct.indexOf("application/json") !== -1) {
        try { _jsonBody = await req.json(); } catch (e) { _jsonBody = null; }
      }
      return _jsonBody;
    }
    const _earlyBody = await bodyJson();
    if (req.method === "POST" && _earlyBody && typeof _earlyBody === "object"
        && _earlyBody.action !== undefined && _earlyBody.token !== undefined
        && _earlyBody.userHash !== undefined && _earlyBody.sign !== undefined) {
      const _vr = await verifyActionEnvelope(_earlyBody);
      if (!_vr.ok) {
        return jsonResponse({
          error: _vr.error,
          code: _vr.code || "ACTION_INVALID",
          tokenExpired: _vr.code === "ACTION_TOKEN_EXPIRED" || _vr.code === "ACTION_TOKEN_INVALID"
        }, _vr.status || 401);
      }
      _verifiedAction = _vr;
      _jsonBody = _vr.payload;
    }
    function verifyActionName(expected) {
      if (!_verifiedAction) {
        return { error: "缺少动作令牌与请求签名，请重新登录", code: "ACTION_REQUIRED" };
      }
      if (expected && _verifiedAction.action !== expected) {
        return { error: "动作与请求签名不匹配", code: "ACTION_MISMATCH" };
      }
      return null;
    }

 if (path === "/health") {
      return jsonResponse({ ok: true, time: new Date().toISOString(), build: "free-thirdpay-20270102-b" });
    }

    // ========== 国家/地区判断（用于地区限制） ==========
    if (path === "/geo") {
      return jsonResponse({ country: await resolveCountryCode(req) });
    }

    // ========== 全站门禁状态（维护/地区限制由后端决定，前端只负责展示） ==========
    if (path === "/gate/status" && (req.method === "GET" || req.method === "POST")) {
      const gcfg = accessConfig();
      let gcc = "";
      try { gcc = String(await resolveCountryCode(req) || "").toUpperCase(); } catch (e) {}
      return jsonResponse({
        ok: true,
        maintenance: gcfg.maintenance,
        geoBlocked: !!gcc && gcfg.hardBlockedCountries.indexOf(gcc) > -1,
        regionRestricted: !!gcc && gcfg.regionRestrictedCountries.indexOf(gcc) > -1,
        country: gcc || "UNKNOWN"
      });
    }

    // 表结构自愈：每个进程只执行一次，且并行执行。
    // 原实现每个 API 请求都串行 await 13 次 Turso 往返，是页面加载慢的主因之一。
    if (!_schemaEnsurePromise) {
      const schemaTasks = [
        "CREATE TABLE IF NOT EXISTS oauth_tokens (token TEXT PRIMARY KEY, username TEXT NOT NULL, expires_at INTEGER DEFAULT 0, created_at TEXT, last_used_at TEXT)",
        "ALTER TABLE oauth_tokens ADD COLUMN last_used_at TEXT DEFAULT ''",
        "ALTER TABLE users ADD COLUMN email TEXT DEFAULT ''",
        "ALTER TABLE registrations ADD COLUMN email TEXT DEFAULT ''",
        "ALTER TABLE users ADD COLUMN frozen INTEGER DEFAULT 0",
        "ALTER TABLE user_levels ADD COLUMN theme TEXT DEFAULT 'default'",
        "ALTER TABLE user_levels ADD COLUMN avatar_frame TEXT DEFAULT 'none'",
        "ALTER TABLE user_levels ADD COLUMN bio TEXT DEFAULT ''",
        "ALTER TABLE user_levels ADD COLUMN location TEXT DEFAULT ''",
        "ALTER TABLE user_levels ADD COLUMN joined_at TEXT DEFAULT ''",
        "ALTER TABLE user_levels ADD COLUMN cover TEXT DEFAULT ''",
        "ALTER TABLE user_levels ADD COLUMN last_wheel_free TEXT DEFAULT ''",
        "ALTER TABLE user_levels ADD COLUMN discount_backup TEXT DEFAULT '[]'",
        // 玉国个人钱包（玉币为虚构币，1 玉币 = 10 元人民币仅作站内换算展示）
        "CREATE TABLE IF NOT EXISTS wallet_accounts (user_id TEXT PRIMARY KEY, balance_cents INTEGER NOT NULL DEFAULT 0, created_at TEXT, updated_at TEXT)",
        "CREATE TABLE IF NOT EXISTS yuguo_id_docs (doc_no TEXT PRIMARY KEY, pw_hash TEXT NOT NULL, holder_name TEXT DEFAULT '', bound_user_id TEXT DEFAULT '', bound_at TEXT DEFAULT '', status TEXT DEFAULT 'active', created_at TEXT, updated_at TEXT, preset_cents INTEGER NOT NULL DEFAULT 0)",
        "ALTER TABLE yuguo_id_docs ADD COLUMN preset_cents INTEGER NOT NULL DEFAULT 0",
        "CREATE TABLE IF NOT EXISTS wallet_ledger (id TEXT PRIMARY KEY, user_id TEXT NOT NULL, delta_cents INTEGER NOT NULL DEFAULT 0, balance_after_cents INTEGER NOT NULL DEFAULT 0, reason TEXT DEFAULT '', operator TEXT DEFAULT '', created_at TEXT)",
        // 充值申请：用户在前端直接提交（金额 + 玉国金融卡号 + 口令摘要），管理员审核后入账
        "CREATE TABLE IF NOT EXISTS recharge_requests (id TEXT PRIMARY KEY, user_id TEXT NOT NULL, amount TEXT DEFAULT '', card_no TEXT DEFAULT '', pw_hash TEXT DEFAULT '', status TEXT DEFAULT 'pending', created_at TEXT, updated_at TEXT, operator TEXT DEFAULT '', note TEXT DEFAULT '')",
        // 第三方支付流水：玉国个人钱包为合作站点扣款的订单流水（订单号唯一，防重复支付）
        "CREATE TABLE IF NOT EXISTS third_party_payments (order_no TEXT PRIMARY KEY, user_id TEXT NOT NULL, product TEXT DEFAULT '', amount_cny_cents INTEGER DEFAULT 0, coin_cents INTEGER DEFAULT 0, origin TEXT DEFAULT '', status TEXT DEFAULT 'paid', created_at TEXT)",
      ];
      _schemaEnsurePromise = Promise.allSettled(schemaTasks.map(function (sql) {
        return execTurso(sql, []);
      }));
      _schemaEnsurePromise.catch(function () {});
    }
    try { await _schemaEnsurePromise; } catch (e) {}

    // ========== 密码哈希：PBKDF2-HMAC-SHA256 ==========
    // 原实现是单轮 SHA-256(SALT + 密码)，且 SALT 硬编码在公开仓库里：
    // 拿到任一哈希即可 GPU 每秒上亿次离线爆破，盐本身也失去意义。
    // 现在改为 PBKDF2（12 万次迭代 + 每用户随机盐 + 服务端 pepper）。
    const PASSWORD_PEPPER = process.env.PASSWORD_PEPPER || "";
    async function hashPassword(password) {
      // 入参可能是明文，也可能是前端已算好的 sha256$ 摘要；
      // 两种都作为 secret 再套一层慢哈希，从而在不改前端的前提下完成升级。
      return await pbkdf2Hash(String(password || ""), { pepper: PASSWORD_PEPPER, iterations: 20000 });
    }

    // 兼容「pepper 后补配置」：先用当前 pepper 校验，失败再试空 pepper。
    // 命中空 pepper 说明该哈希是在未配置 pepper 时生成的，返回 needsRehash，
    // 由调用方用当前 pepper 重写，逐步完成轮换（否则补配 pepper 会让老用户全部登不上）。
    async function verifyPasswordHash(secret, stored, opts) {
      const o = opts || {};
      const iterations = Number(o.iterations || 20000);
      const r = await pbkdf2Verify(String(secret), stored, { pepper: PASSWORD_PEPPER, iterations: iterations });
      if (r.ok || !PASSWORD_PEPPER) return r;
      const legacy = await pbkdf2Verify(String(secret), stored, { pepper: "", iterations: iterations });
      if (legacy.ok) return { ok: true, needsRehash: true };
      return r;
    }

    // ========== SQL 安全校验层（防注入/防删库） ==========
    const ALLOWED_TABLES = [
      "users","vouchers","points_records","points_logs","points_accounts","chat_messages",
      "notifications","notification_replies","blacklist","urgent_blacklist","registrations",
      "whitelist","sys_config","test_ping","test_users","oauth_tokens","task_rewards",
      "user_levels","lottery_tickets","lottery_records","win_wall","risk_control",
      "user_monthly_rewards","user_outfits","community_statuses","community_likes","community_comments","community_bans","email_verifications","sqlite_sequence","ledger","audit_logs","sessions","farm_data",
      "game_shop_stock","game_shelves","game_farm_plots","game_engine_state","game_engine_log",
      "wallet_accounts","wallet_ledger","yuguo_id_docs","recharge_requests","third_party_payments"
    ];
    const DANGER_KEYWORDS = ["DROP","ATTACH","DETACH","VACUUM","REINDEX","TRIGGER","TRUNCATE","PRAGMA"];

    function assertSqlSafe(sql) {
      if (!sql || typeof sql !== "string") throw new Error("sql 必须是字符串");
      const trimmed = sql.trim();
      const upper = trimmed.toUpperCase().replace(/\s+/g, " ");
      // 1) 禁止多语句（防堆叠注入）
      const semis = (trimmed.match(/;/g) || []).length;
      if (semis > 1) throw new Error("禁止多语句执行");
      if (semis === 1 && !/;$/.test(trimmed)) throw new Error("SQL 格式异常");
      // 2) 危险关键字黑名单
      for (let i = 0; i < DANGER_KEYWORDS.length; i++) {
        if (new RegExp("\\b" + DANGER_KEYWORDS[i] + "\\b", "i").test(upper)) {
          throw new Error("禁止危险语句: " + DANGER_KEYWORDS[i]);
        }
      }
      // 3) ALTER 只允许 ADD COLUMN（迁移用）
      if (/^ALTER\s+/i.test(trimmed)) {
        if (!/^ALTER\s+TABLE\s+[A-Za-z_0-9]+\s+ADD\s+COLUMN\s+/i.test(trimmed)) {
          throw new Error("只允许 ADD COLUMN 迁移语句");
        }
      }
      // 4) UPDATE / DELETE 强制 WHERE（防全表修改/清空）
      if (/^(UPDATE|DELETE)\s+/i.test(trimmed)) {
        if (!/\bWHERE\b/i.test(upper)) throw new Error("UPDATE/DELETE 必须带 WHERE");
      }
      // 5) 建表只允许 IF NOT EXISTS 且表名白名单（防 CREATE TABLE AS 拖库）
      if (/^CREATE\s+/i.test(trimmed)) {
        const mTable = trimmed.match(/^CREATE\s+TABLE\s+(?:IF\s+NOT\s+EXISTS\s+)?([A-Za-z_0-9]+)/i);
        if (mTable) {
          if (ALLOWED_TABLES.indexOf(mTable[1].toLowerCase()) === -1) throw new Error("非法建表: " + mTable[1]);
          if (!/IF\s+NOT\s+EXISTS/i.test(upper)) throw new Error("建表必须 IF NOT EXISTS");
        } else {
          const mIdx = trimmed.match(/^CREATE\s+INDEX\s+(?:IF\s+NOT\s+EXISTS\s+)?[A-Za-z_0-9]+\s+ON\s+([A-Za-z_0-9]+)/i);
          if (!mIdx) throw new Error("非法 CREATE 语句");
          if (ALLOWED_TABLES.indexOf(mIdx[1].toLowerCase()) === -1) throw new Error("非法建索引表: " + mIdx[1]);
        }
      }
      // 6) 表名白名单已移除（正则提取不可靠，Keep: 危险关键字 + 多语句 + WHERE 强制等硬规则）
      // 7) 积分安全：禁止通过 /sql 直接修改 users.points（强制走 /points 账务入账）
      if (/\bUPDATE\s+users\s/i.test(trimmed) && /\bpoints\b/i.test(trimmed)) {
        throw new Error("禁止直接操作积分字段，请通过 /points 端点操作");
      }
      if (/\bINSERT\s+(?:OR\s+\w+\s+)?INTO\s+users\s/i.test(trimmed) && /\bpoints\b/i.test(trimmed)) {
        throw new Error("禁止直接操作积分字段，请通过 /points 端点操作");
      }
      // 8) 身份/账务类表禁止走通用 SQL 通道：
      //    管理员后台只需要读，写必须走具名操作，
      //    避免“一条 UPDATE 就把任意账号改成 admin / 直接造一条会话”。
      const SENSITIVE_WRITE = ["sessions","oauth_tokens","users","registrations","ledger","audit_logs","email_verifications","email_bindings","wallet_accounts","wallet_ledger","yuguo_id_docs","recharge_requests","third_party_payments"];
      if (/^(INSERT|UPDATE|DELETE|REPLACE)\s/i.test(trimmed)) {
        for (let i = 0; i < SENSITIVE_WRITE.length; i++) {
          const t = SENSITIVE_WRITE[i];
          if (new RegExp("^(INSERT|UPDATE|DELETE|REPLACE)\\b[^;]*\\b" + t + "\\b", "i").test(trimmed)) {
            throw new Error("禁止通过 /sql 写身份/账务表: " + t);
          }
        }
      }
      // 9) UPDATE/DELETE 必须带参数占位符：拦住 UPDATE x SET y=1 WHERE 1 这类全表操作
      if (/^(UPDATE|DELETE)\s/i.test(trimmed) && trimmed.indexOf("?") === -1) {
        throw new Error("UPDATE/DELETE 必须使用参数占位符");
      }
    }

    // ========== 通用：执行 Turso 请求 ==========
    const normalizeNegativePoints = async function() {
      if (_negativePointsFixed) return;
      _negativePointsFixed = true;
      try { await execTurso("UPDATE users SET points=0 WHERE points<0", []); } catch (e) {}
    };
    async function execTurso(sql, params) {
      const tursoReq = {
        requests: [{
          type: "execute",
          stmt: { sql, args: (params || []).map(function(v) { return { type: "text", value: String(v) }; }) },
        }],
      };

      const tursoRes = await fetch(TURSO_API, {
        method: "POST",
        headers: {
          Authorization: `Bearer ${TURSO_TOKEN}`,
          "Content-Type": "application/json",
        },
        body: JSON.stringify(tursoReq),
      });

      const rawText = await tursoRes.text();
      let data;
      try { data = JSON.parse(rawText); } catch (e) { throw new Error("Turso 返回非JSON: " + rawText.substring(0, 200)); }

      // 检查 Turso pipeline 内部错误（如表不存在、权限不足等）
      if (data && data.results && Array.isArray(data.results)) {
        for (var i = 0; i < data.results.length; i++) {
          if (data.results[i].error) {
            throw new Error("Turso 错误: " + (data.results[i].error.message || JSON.stringify(data.results[i].error)));
          }
        }
      }

      if (!tursoRes.ok) {
        throw new Error("Turso HTTP " + tursoRes.status + ": " + rawText.substring(0, 200));
      }

      return { ok: tursoRes.ok, status: tursoRes.status, data, rawText };
    }

    // 邮件发送诊断日志（落库便于排查，不记录密钥）
    async function recordMailDiag(flow, provider, ok, detail) {
      try {
        if (!_mailDiagReady) {
          await execTurso("CREATE TABLE IF NOT EXISTS mail_diag_logs (id TEXT PRIMARY KEY, created_at TEXT, flow TEXT, provider TEXT, ok INTEGER, detail TEXT)", []);
          _mailDiagReady = true;
        }
        const id = "md_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
        await execTurso("INSERT INTO mail_diag_logs (id, created_at, flow, provider, ok, detail) VALUES (?,?,?,?,?,?)", [id, new Date().toISOString(), flow, provider, ok ? 1 : 0, String(detail || "").slice(0, 300)]);
      } catch (e) {}
    }

    // ========== 审计日志（详细、仅追加，全部写入数据库） ==========
    function getClientInfo() {
      const h = req.headers || {};
      let ip = h.get("cf-connecting-ip") || h.get("x-real-ip") || h.get("x-forwarded-for") || "";
      if (ip.indexOf(",") > -1) ip = ip.split(",")[0].trim();
      const ua = h.get("user-agent") || "";
      return { ip, ua };
    }

    // ========== 跨实例限流（Turso 存储） ==========
    // 进程内计数器在 Val.town 的冷启动/多实例下会重置，这里补一层数据库计数。
    async function guardRate(key, limit, windowSec) {
      const limited = await isRateLimited(execTurso, key, limit, windowSec);
      if (limited) {
        logAudit("RATE_LIMITED", String(key).slice(0, 60), "", "", "触发限流: " + key, "guard", "", "blocked");
      }
      return limited;
    }

    // 只读检查，不递增计数（用于登录失败计数：先看历史、失败才累加）
    async function guardRatePeek(key, limit, windowSec) {
      return await isRateLimited(execTurso, key, limit, windowSec, { peek: true });
    }

    function logAudit(action, operator, targetType, targetId, detail, endpoint, bizNo, status) {
      const { ip, ua } = getClientInfo();
      const aid = "aud_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
      const now = new Date().toISOString();
      const st = status || "ok";
      try {
        execTurso(
          "INSERT INTO audit_logs (id, action, operator, target_type, target_id, detail, endpoint, ip, ua, biz_no, status, created_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
          [aid, String(action || "").slice(0, 60), String(operator || "anonymous").slice(0, 60),
           String(targetType || "").slice(0, 40), String(targetId || "").slice(0, 100),
           String(detail || "").slice(0, 500), String(endpoint || "").slice(0, 40),
           ip, String(ua).slice(0, 200), String(bizNo || "").slice(0, 80), st, now]
        ).catch(function() {});
      } catch (e) {}
    }

    // 一次性归一：历史遗留的负积分统一归零（余额永不为负）
    try { await normalizeNegativePoints(); } catch (e) {}

    // ========== 具名数据库操作目录（客户端只能传 op 名，SQL 只存在于服务端） ==========
    // auth: public=无需登录 | user=需登录 | admin=需管理员
    // owner: params 中必须是当前登录用户名的下标
    // voucher: params 中存放凭证 id 的下标（-1 表示最后一个），服务端校验凭证归属
    const DB_OPS = {
  "vouchers.list_mine": { sql: "SELECT * FROM vouchers WHERE user_id=? AND user_id NOT LIKE '【%】%' AND shop_name NOT LIKE '【%】%' ORDER BY created_at DESC LIMIT 500", auth: "user", owner: 0 },
  // 列表接口不返回几 MB 的 base64 图片/签名（免费 0.1 核实例拉全量会被拖死），详情按需用 vouchers.get_by_id 取
  "vouchers.list_all": { sql: "SELECT id, user_id, order_type, shop_name, '' AS shop_photo, '' AS order_photos, latitude, longitude, amount, discounted_amount, discount, status, payment_status, payment_method, remark, '' AS signature, reject_reason, platform, order_no, '' AS product_photo, '' AS shopping_photos, electric_category, electric_brand, electric_apply_amount, electric_subsidy_rate, electric_subsidy_amount, review_result, final_price, is_urgent, urgent_reason, urgent_username, urgent_time, created_at, updated_at FROM vouchers WHERE substr(user_id, 1, 1) <> '【' AND substr(shop_name, 1, 1) <> '【' ORDER BY created_at DESC LIMIT 500", auth: "admin" },
  // 凭证 id 是连续整数，不加归属校验即可枚举全站凭证（姓名/门店/金额/折扣）
  "vouchers.get_by_id": { sql: "SELECT * FROM vouchers WHERE id=? LIMIT 1", auth: "user", voucher: 0 },
  "vouchers.next_id": { sql: "SELECT COALESCE(MAX(CAST(id AS INTEGER)), 0) + 1 AS next_id FROM vouchers", auth: "user" },
  // 结算入账只能由管理员确认（用户不得自行把凭证标记为已完成交易）
  "vouchers.mark_completed": { sql: "UPDATE vouchers SET payment_status='completed', payment_method=COALESCE(NULLIF(?,''),payment_method), status='已完成交易', updated_at=? WHERE id=?", auth: "admin" },
  // 用户可申报「我已付款」，但必须是审核通过后的凭证，且仅进入待确认状态，不产生结算
  "vouchers.mark_paid": { auth: "user", voucher: 2, run: async function (p, sess) {
    var id = String(p[2] || "");
    var cur = await dbOne("SELECT status FROM vouchers WHERE id=?", [id]);
    if (!cur) return { ok: false, error: "凭证不存在" };
    var st = String(cur[0] || "");
    if (sess.role !== "admin" && ["approved", "paid"].indexOf(st) === -1) {
      return { ok: false, error: "凭证审核通过后才能提交付款" };
    }
    var r = await execTurso("UPDATE vouchers SET payment_status='paid', payment_method=COALESCE(NULLIF(?,''),payment_method), status='已付款·待确认', updated_at=? WHERE id=?", [p[0], p[1], id]);
    if (!r.ok) return { ok: false, error: "更新失败" };
    return { ok: true, affectedRowCount: 1 };
  } },
  "chat.list": { sql: "SELECT * FROM chat_messages WHERE user_id=? ORDER BY created_at ASC LIMIT 500", auth: "public", optionalAuth: true, owner: 0, allowAnonChannel: true },
  "chat.send": { sql: "INSERT INTO chat_messages (id, user_id, sender, content, image_url, is_read, created_at) VALUES (?,?,?,?,?,0,?)", auth: "public", optionalAuth: true, owner: 1, anonRewrite: { 2: "user" }, forceSenderForUser: true, allowAnonChannel: true },
  "chat.users": { sql: "SELECT user_id, MAX(created_at) AS last_at FROM chat_messages GROUP BY user_id ORDER BY last_at DESC", auth: "admin" },
  "vouchers.users": { sql: "SELECT DISTINCT user_id FROM vouchers ORDER BY user_id ASC LIMIT 1000", auth: "admin" },
  "chat.mark_read": { sql: "UPDATE chat_messages SET is_read=1 WHERE user_id=?", auth: "user", owner: 0 },
  "levels.get": { sql: "SELECT * FROM user_levels WHERE user_id=? LIMIT 1", auth: "user", owner: 0 },
  "vouchers.delete": { auth: "user", voucher: 0, run: async function (p, sess) {
    var id = String(p[0] || "");
    if (sess.role !== "admin") {
      var cur = await dbOne("SELECT status FROM vouchers WHERE id=?", [id]);
      if (!cur) return { ok: false, error: "凭证不存在" };
      var st = String(cur[0] || "");
      if (["待审核", "pending", ""].indexOf(st) === -1) {
        return { ok: false, error: "凭证已进入审核/交易流程，不能删除" };
      }
    }
    var r = await execTurso("DELETE FROM vouchers WHERE id=?", [id]);
    if (!r.ok) return { ok: false, error: "删除失败" };
    return { ok: true, affectedRowCount: 1 };
  } },
  "vouchers.update_lottery": { sql: "UPDATE vouchers SET discount=?, final_price=?, updated_at=? WHERE id=?", auth: "admin" },
  "reg.list": { sql: "SELECT * FROM registrations ORDER BY created_at DESC LIMIT 500", auth: "admin" },
  "reg.approve": { auth: "admin", run: async function (p) {
    var id = String(p[0] || "");
    var r = await execTurso("UPDATE registrations SET review_status='approved' WHERE id=?", [id]);
    if (!r.ok) return { ok: false, error: "操作失败" };
    // 同步 users 表审核状态（邮箱注册/OAuth 注册会写入 users 表）
    var row = await dbOne("SELECT username FROM registrations WHERE id=?", [id]);
    if (row && row[0]) {
      await execTurso("UPDATE users SET review_status='approved', updated_at=? WHERE id=?", [new Date().toISOString(), row[0]]);
    }
    return { ok: true, affectedRowCount: 1 };
  } },
  "reg.reject": { auth: "admin", run: async function (p) {
    var id = String(p[0] || "");
    var r = await execTurso("UPDATE registrations SET review_status='rejected' WHERE id=?", [id]);
    if (!r.ok) return { ok: false, error: "操作失败" };
    var row = await dbOne("SELECT username FROM registrations WHERE id=?", [id]);
    if (row && row[0]) {
      await execTurso("UPDATE users SET review_status='rejected', updated_at=? WHERE id=?", [new Date().toISOString(), row[0]]);
    }
    return { ok: true, affectedRowCount: 1 };
  } },
  "reg.find_approved": { sql: "SELECT id, username, full_name, review_status, created_at FROM registrations WHERE username=? AND review_status='approved' LIMIT 1", auth: "admin" },
  "reg.find_pending": { sql: "SELECT id, username, created_at FROM registrations WHERE username=? AND review_status='pending' LIMIT 1", auth: "admin" },
  "reg.create": { auth: "public", usernameParam: 1, run: async function (p) {
    var plain = String(p[2] == null ? "" : p[2]);
    if (!plain) return { ok: false, error: "缺少密码" };
    var hash = await hashPasswordCloud(plain, { pepper: PASSWORD_PEPPER });
    var r = await execTurso("INSERT INTO registrations (id, username, password_hash, full_name, birthdate, country, province, city, referrer, review_status, created_at) VALUES (?,?,?,?,?,?,?,?,?,'pending',?)",
      [p[0], p[1], hash, p[3] || "", p[4] || "", p[5] || "", p[6] || "", p[7] || "", p[8] || "", p[9] || new Date().toISOString()]);
    if (!r.ok) return { ok: false, error: "提交失败" };
    return { ok: true, affectedRowCount: 1 };
  } },
  "reg.pending_list": { sql: "SELECT * FROM registrations WHERE review_status='pending' ORDER BY created_at DESC", auth: "admin" },
  "reg.referrals": { sql: "SELECT * FROM registrations WHERE referrer=? AND review_status='approved' ORDER BY created_at DESC", auth: "user", owner: 0 },
  "notif.send": { sql: "INSERT INTO notifications (id, title, content, target_users, created_at) VALUES (?,?,?,?,?)", auth: "admin" },
  "notif.list": { sql: "SELECT * FROM notifications ORDER BY created_at DESC LIMIT 200", auth: "user" },
  "notif.reply": { sql: "INSERT INTO notification_replies (notification_id, username, message, created_at) VALUES (?,?,?,?)", auth: "user", owner: 1 },
  "notif.replies": { sql: "SELECT * FROM notification_replies WHERE notification_id=? ORDER BY created_at ASC", auth: "user" },
  "vouchers.urgent_mark": { auth: "user", owner: 1, voucher: 4, run: async function (p, sess) {
    var id = String(p[4] || "");
    if (sess.role !== "admin") {
      var ban = await dbOne("SELECT reason, until FROM urgent_blacklist WHERE username=? LIMIT 1", [sess.username]);
      if (ban) {
        var until = String(ban[1] || "");
        var active = (until === "permanent" || !until) || (isFinite(new Date(until).getTime()) && new Date(until).getTime() > Date.now());
        if (active) return { ok: false, error: "您已被加入加急黑名单，暂时不可申请加急" };
      }
      var cur = await dbOne("SELECT status FROM vouchers WHERE id=?", [id]);
      var st = cur ? String(cur[0] || "") : "";
      if (cur && ["待审核", "pending", ""].indexOf(st) === -1) {
        return { ok: false, error: "只能对未审核的凭证申请加急" };
      }
    }
    var r = await execTurso("UPDATE vouchers SET is_urgent=1, urgent_reason=?, urgent_username=?, urgent_time=?, updated_at=? WHERE id=?", p);
    if (!r.ok) return { ok: false, error: "操作失败" };
    return { ok: true, affectedRowCount: 1 };
  } },
  "vouchers.urgent_remove": { sql: "UPDATE vouchers SET is_urgent=0, urgent_reason='', urgent_username='', urgent_time='', updated_at=? WHERE id=?", auth: "user", voucher: 1 },
  "vouchers.urgent_info": { sql: "SELECT is_urgent, urgent_reason, urgent_username, urgent_time FROM vouchers WHERE id=? LIMIT 1", auth: "user", voucher: 0 },
  // 改密：仅允许本人或管理员，并强制回收旧会话/旧 OAuth 凭证（改密后旧 Token 立即失效）
  "users.update_password": { auth: "user", owner: 2, run: async function (p, sess) {
    var id = String(p[2] || "");
    var input = String(p[0] == null ? "" : p[0]);
    if (!input) return { ok: false, error: "缺少新密码" };
    // 兼容旧版前端传来的 SHA-256 摘要；新前端传明文则派生 PBKDF2
    var hash = /^(sha256\$)?[0-9a-f]{64}$/i.test(input)
      ? ("sha256$" + input.replace(/^sha256\$/i, ""))
      : await hashPasswordCloud(input, { pepper: PASSWORD_PEPPER });
    var r = await execTurso("UPDATE users SET password_hash=?, updated_at=? WHERE id=?", [hash, p[1], id]);
    if (!r.ok) return { ok: false, error: "更新失败" };
    await revokeUserSessions(id, sess);
    return { ok: true, affectedRowCount: 1, sessionsRevoked: true };
  } },
  "reg.update_password": { auth: "user", owner: 1, run: async function (p, sess) {
    var username = String(p[1] || "");
    var input = String(p[0] == null ? "" : p[0]);
    if (!input) return { ok: false, error: "缺少新密码" };
    var hash = /^(sha256\$)?[0-9a-f]{64}$/i.test(input)
      ? ("sha256$" + input.replace(/^sha256\$/i, ""))
      : await hashPasswordCloud(input, { pepper: PASSWORD_PEPPER });
    var r = await execTurso("UPDATE registrations SET password_hash=? WHERE username=? AND review_status='approved'", [hash, username]);
    if (!r.ok) return { ok: false, error: "更新失败" };
    try { await execTurso("UPDATE users SET password_hash=?, updated_at=? WHERE id=?", [hash, new Date().toISOString(), username]); } catch (e) {}
    await revokeUserSessions(username, sess);
    return { ok: true, affectedRowCount: 1, sessionsRevoked: true };
  } },
  "users.profile": { sql: "SELECT * FROM users WHERE id=? LIMIT 1", auth: "user", owner: 0, strip: ["password_hash"] },
  "oauth.token_get": { sql: "SELECT * FROM oauth_tokens WHERE token=? LIMIT 1", auth: "admin" },
  "oauth.token_delete": { sql: "DELETE FROM oauth_tokens WHERE token=?", auth: "admin" },
  "oauth.token_touch": { sql: "UPDATE oauth_tokens SET last_used_at=? WHERE token=?", auth: "admin" },
  "admin_config.get": { sql: "SELECT value FROM admin_config WHERE key=?", auth: "admin" },
  "admin_config.set": { sql: "INSERT OR REPLACE INTO admin_config (key, value, updated_at) VALUES (?,?,?)", auth: "admin" },
  "admin_config.list": { sql: "SELECT key, value FROM admin_config", auth: "admin" },
  "bl.urgent_add": { sql: "INSERT OR REPLACE INTO urgent_blacklist (username, reason, from_time, until, operator, created_at) VALUES (?,?,?,?,?,?)", auth: "admin" },
  "bl.urgent_remove": { sql: "DELETE FROM urgent_blacklist WHERE username=?", auth: "admin" },
  "bl.urgent_list": { sql: "SELECT * FROM urgent_blacklist ORDER BY created_at DESC LIMIT 500", auth: "admin" },
  "bl.add": { sql: "INSERT OR REPLACE INTO blacklist (username, reason, time, type, until, created_at) VALUES (?,?,?,?,?,?)", auth: "admin" },
  "bl.remove": { sql: "DELETE FROM blacklist WHERE username=?", auth: "admin" },
  "bl.list": { sql: "SELECT * FROM blacklist ORDER BY created_at DESC LIMIT 500", auth: "admin" },
  "community.list": { sql: "SELECT * FROM community_statuses ORDER BY created_at DESC LIMIT 200", auth: "user" },
  "community.list_rowid": { sql: "SELECT rowid AS rid, * FROM community_statuses ORDER BY created_at DESC LIMIT 200", auth: "user" },
  "community.post": { sql: "INSERT INTO community_statuses (username, content, created_at) VALUES (?,?,?)", auth: "user", owner: 0 },
  "community.bans": { sql: "SELECT * FROM community_bans ORDER BY created_at DESC LIMIT 500", auth: "admin" },
  "community.ban_get": { sql: "SELECT * FROM community_bans WHERE user_id=? ORDER BY id DESC LIMIT 1", auth: "user", owner: 0 },
  "community.ban_find": { sql: "SELECT id FROM community_bans WHERE user_id=? LIMIT 1", auth: "admin" },
  "community.ban_insert": { sql: "INSERT INTO community_bans (user_id, banned_until, reason, created_by, created_at) VALUES (?,?,?,?,?)", auth: "admin" },
  "community.ban_update": { sql: "UPDATE community_bans SET banned_until=?, reason=?, created_by=?, created_at=? WHERE id=?", auth: "admin" },
  "community.ban_remove": { sql: "DELETE FROM community_bans WHERE user_id=?", auth: "admin" },
  "community.status_delete": { sql: "DELETE FROM community_statuses WHERE id=?", auth: "admin" },
  "levels.list": { sql: "SELECT * FROM user_levels LIMIT 500", auth: "user" },
  // 用户等级/资料：非管理员只能改展示资料，抽奖券、免费转盘、折扣备份等关键字段以数据库为准
  "levels.upsert": { auth: "user", owner: 0, run: async function (p, sess) {
    var uid = String(p[0] || "");
    if (sess.role !== "admin") {
      if (uid !== String(sess.username)) return { ok: false, error: "无权操作他人数据" };
      var cur = await dbOne("SELECT level, exp, streak_days, total_vouchers, basic_tickets, rare_tickets, last_login, last_upload, badges, last_wheel_free, discount_backup FROM user_levels WHERE user_id=?", [uid]);
      var clampInt = function (v, lo, hi) {
        var n = parseInt(v, 10);
        if (!isFinite(n)) n = lo;
        return Math.max(lo, Math.min(hi, n));
      };
      p[1] = clampInt(p[1], 1, 100);
      p[2] = clampInt(p[2], 0, 1000000);
      p[3] = clampInt(p[3], 0, 3650);
      p[4] = clampInt(p[4], 0, 100000);
      // 关键字段一律保留数据库原值（无记录则用安全默认值），防止客户端伪造
      p[5] = cur ? cur[4] : 0;
      p[6] = cur ? cur[5] : 0;
      p[9] = cur ? cur[8] : "[]";
      p[17] = cur ? cur[9] : "";
      p[18] = cur ? cur[10] : "[]";
      p[21] = new Date().toISOString();
    }
    var r = await execTurso(
      "INSERT OR REPLACE INTO user_levels (user_id, level, exp, streak_days, total_vouchers, basic_tickets, rare_tickets, last_login, last_upload, badges, avatar, theme, avatar_frame, bio, location, joined_at, cover, last_wheel_free, discount_backup, nickname, real_name, updated_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
      p
    );
    if (!r.ok) return { ok: false, error: "更新失败" };
    return { ok: true, affectedRowCount: 1 };
  } },
  "tickets.count": { sql: "SELECT COUNT(*) AS cnt FROM lottery_tickets WHERE user_id=? AND status='unused' AND expires_at > ?", auth: "user", owner: 0 },
  "tickets.expired_count": { sql: "SELECT COUNT(*) AS cnt FROM lottery_tickets WHERE user_id=? AND (status='expired' OR expires_at <= ?)", auth: "user", owner: 0 },
  "tickets.add": { sql: "INSERT INTO lottery_tickets (id, user_id, ticket_type, source, status, expires_at, created_at) VALUES (?,?,?,?,'unused',?,?)", auth: "admin" },
  "tickets.use": { sql: "UPDATE lottery_tickets SET status='used', used_at=? WHERE id=(SELECT id FROM lottery_tickets WHERE user_id=? AND status='unused' AND expires_at > ? LIMIT 1)", auth: "user", owner: 1 },
  "tickets.expire_old": { sql: "UPDATE lottery_tickets SET status='expired' WHERE status IN ('unused','used') AND expires_at <= ? AND user_id=?", auth: "user", owner: 1 },
  // 抽奖记录只允许由 /lottery/draw 服务端写入，前端不得自行伪造中奖结果
  "lottery.record_add": { auth: "admin", sql: "INSERT INTO lottery_records (id, user_id, voucher_id, pool_type, prize_id, prize_name, prize_cash, prize_rate, voucher_amount, final_reward, is_win, created_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)" },
  "winwall.list": { sql: "SELECT * FROM win_wall ORDER BY created_at DESC LIMIT 200", auth: "user" },
  // 中奖墙仅接受服务端已开奖记录对应的奖项，防止客户端随意编造中奖信息
  "winwall.add": { auth: "user", owner: 1, run: async function (p, sess) {
    var uid = String(p[1] || "");
    if (sess.role !== "admin" && uid !== String(sess.username)) return { ok: false, error: "无权操作他人数据" };
    var prizeName = String(p[2] || "");
    var since = new Date(Date.now() - 10 * 60 * 1000).toISOString();
    var match = await dbOne("SELECT 1 FROM lottery_draws WHERE user_id=? AND discount=? AND created_at>=? LIMIT 1", [uid, prizeName, since]);
    if (!match && sess.role !== "admin") return { ok: false, error: "无对应有效开奖记录" };
    var cash = Math.max(0, Math.min(100000, parseFloat(p[3]) || 0));
    var r = await execTurso("INSERT INTO win_wall (id, user_id, prize_name, prize_cash, pool_type, voucher_amount, created_at) VALUES (?,?,?,?,?,?,?)",
      [String(p[0] || ""), uid, prizeName.slice(0, 40), cash, String(p[4] || "basic"), Math.max(0, parseFloat(p[5]) || 0), String(p[6] || new Date().toISOString())]);
    if (!r.ok) return { ok: false, error: "写入失败" };
    return { ok: true, affectedRowCount: 1 };
  } },
  "tasks.list": { sql: "SELECT * FROM task_rewards WHERE user_id=? ORDER BY created_at DESC", auth: "user", owner: 0 },
  // 任务奖励流水仅做展示同步：用户只能写自己、奖励额度强制限制在安全范围
  "tasks.add": { auth: "user", owner: 1, run: async function (p, sess) {
    var uid = String(p[1] || "");
    if (sess.role !== "admin" && uid !== String(sess.username)) return { ok: false, error: "无权操作他人数据" };
    var amt = Number(p[4] || 0);
    if (!isFinite(amt) || amt < 0 || amt > 500) amt = 0;
    var r = await execTurso("INSERT INTO task_rewards (id, user_id, task_id, reward_type, reward_amount, claimed_at, created_at) VALUES (?,?,?,?,?,?,?)",
      [String(p[0] || ""), uid, String(p[2] || "").slice(0, 60), String(p[3] || "").slice(0, 30), amt, String(p[5] || new Date().toISOString()), String(p[6] || new Date().toISOString())]);
    if (!r.ok) return { ok: false, error: "写入失败" };
    return { ok: true, affectedRowCount: 1 };
  } },
  "outfits.list": { sql: "SELECT outfit_id FROM user_outfits WHERE user_id=? ORDER BY unlocked_at ASC", auth: "user", owner: 0 },
  "outfits.unlock": { sql: "INSERT OR IGNORE INTO user_outfits (id, user_id, outfit_id, unlocked_at) VALUES (?,?,?,?)", auth: "user", owner: 1 },
  "risk.get": { sql: "SELECT * FROM risk_control WHERE id='global' LIMIT 1", auth: "user" },
  "risk.update": { sql: "INSERT OR REPLACE INTO risk_control (id, monthly_budget, monthly_spent, per_user_monthly_cap, per_ticket_cap, rare_pool_open, month_key, updated_at) VALUES ('global',?,?,?,?,?,?,?)", auth: "admin" },
  "monthly.get": { sql: "SELECT * FROM user_monthly_rewards WHERE user_id=? AND month_key=? LIMIT 1", auth: "user", owner: 0 },
  "monthly.add": { sql: "INSERT INTO user_monthly_rewards (id, user_id, month_key, total_reward, draw_count, updated_at) VALUES (?,?,?,?,1,?) ON CONFLICT(id) DO UPDATE SET total_reward = total_reward + ?, draw_count = draw_count + 1, updated_at=?", auth: "admin" },
  // 建账号：普通用户只能为自己建，且积分/签到/冻结等敏感字段一律由服务端写安全初始值，防止自填积分
  "users.create_account": { auth: "user", owner: 0, run: async function (p, sess) {
    var id = String(p[0] || "");
    var now = new Date().toISOString();
    var rawPw = String(p[1] || "");
    var pw = "";
    if (rawPw && rawPw.indexOf("pbkdf2p$") !== 0) pw = await hashPasswordCloud(rawPw, { pepper: PASSWORD_PEPPER });
    var pts = (sess.role === "admin") ? (parseInt(p[2], 10) || 0) : 0;
    var signIns = (sess.role === "admin") ? String(p[3] || "[]") : "[]";
    var lastIn = (sess.role === "admin") ? String(p[4] || "") : "";
    var streak = (sess.role === "admin") ? (parseInt(p[5], 10) || 0) : 0;
    var frozen = (sess.role === "admin") ? (parseInt(p[6], 10) || 0) : 0;
    var r = await execTurso(
      "INSERT INTO users (id, password_hash, points, sign_ins, last_sign_in, streak_days, frozen, created_at, updated_at) VALUES (?,?,?,?,?,?,?,?,?)",
      [id, pw, pts, signIns, lastIn, streak, frozen, String(p[7] || now), String(p[8] || now)]
    );
    if (!r.ok) return { ok: false, error: "创建失败" };
    return { ok: true, affectedRowCount: 1 };
  } },
  // 积分展示流水由 /points/action 服务端写入，前端不再自行插入
  "points.log_add": { sql: "INSERT INTO points_records (id, user_id, delta, reason, created_at) VALUES (?,?,?,?,?)", auth: "admin" },
  "users.signin_update": { sql: "UPDATE users SET sign_ins = ?, last_sign_in = ?, streak_days = ?, updated_at = ? WHERE id = ?", auth: "admin", owner: 4 },
  "users.signin": { auth: "user", owner: 0, run: async function (p) {
    var userId = String(p[0] || "");
    var today = new Date(Date.now() + 8 * 3600 * 1000).toISOString().slice(0, 10);
    var q = await execTurso("SELECT sign_ins, last_sign_in, streak_days FROM users WHERE id=?", [userId]);
    var inner = q.data?.results?.[0]?.response?.result || q.data?.results?.[0]?.response?.results || q.data?.results?.[0];
    var rows = (inner && inner.rows) ? inner.rows : [];
    if (!rows.length) return { ok: false, error: "账户不存在" };
    var cell = function (r, i) { var v = r[i]; return (v && typeof v === "object") ? v.value : v; };
    var signIns = [];
    try { signIns = JSON.parse(String(cell(rows[0], 0) || "[]")); } catch (e) {}
    if (!Array.isArray(signIns)) signIns = [];
    var last = String(cell(rows[0], 1) || "");
    var streak = Number(cell(rows[0], 2) || 0) || 0;
    if (signIns.indexOf(today) > -1 || last === today) {
      return { ok: true, signedIn: false, streakDays: streak, today: today };
    }
    var y = new Date(Date.now() - 24 * 3600 * 1000 + 8 * 3600 * 1000).toISOString().slice(0, 10);
    streak = (last === y) ? streak + 1 : 1;
    signIns.push(today);
    if (signIns.length > 30) signIns = signIns.slice(-30);
    var now = new Date().toISOString();
    await execTurso("UPDATE users SET sign_ins=?, last_sign_in=?, streak_days=?, updated_at=? WHERE id=?", [JSON.stringify(signIns), today, streak, now, userId]);
    return { ok: true, signedIn: true, streakDays: streak, today: today };
  } },
  "users.set_frozen": { sql: "UPDATE users SET frozen = ?, updated_at = ? WHERE id = ?", auth: "admin" },
  "points.account_get": { sql: "SELECT id, points, sign_ins, last_sign_in, streak_days, frozen FROM users WHERE id = ?", auth: "user", owner: 0 },
  "points.logs_recent": { sql: "SELECT delta, reason, created_at FROM points_records WHERE user_id = ? ORDER BY created_at DESC LIMIT ?", auth: "user", owner: 0 },
  "points.logs_all": { sql: "SELECT delta, reason, created_at FROM points_records WHERE user_id = ? ORDER BY created_at DESC", auth: "user", owner: 0 },
  "users.list_points": { sql: "SELECT id, points, sign_ins, last_sign_in, streak_days, frozen FROM users", auth: "admin" },
      "vouchers.create": { sql: "INSERT OR REPLACE INTO vouchers (id, user_id, shop_name, latitude, longitude, amount, discount, order_photos, payment_method, signature, remark, reject_reason, platform, order_no, product_photo, shopping_photos, electric_category, electric_brand, electric_apply_amount, electric_subsidy_rate, electric_subsidy_amount, review_result, final_price, shop_photo, status, order_type, payment_status, created_at, updated_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", auth: "user", owner: 1, createGuard: true, dailyCreateLimit: 20 },
      "vouchers.update_full": { auth: "user", voucher: -1, run: async function (p, sess) {
        var id = String(p[p.length - 1] || "");
        if (sess.role !== "admin") {
          var cur = await dbOne("SELECT status, discount, final_price FROM vouchers WHERE id=?", [id]);
          if (!cur) return { ok: false, error: "凭证不存在" };
          var st = String(cur[0] || "");
          // 一旦进入审核/交易流程，金额、结算价等关键字段不能再被用户改写
          if (["待审核", "pending", ""].indexOf(st) === -1) {
            return { ok: false, error: "凭证已进入审核/交易流程，不能再修改金额、结算价等关键信息" };
          }
          // 已开奖的凭证：折扣与最终结算价由服务端开奖结果锁定，用户编辑不得覆盖
          var lockedDiscount = String(cur[1] || "");
          var lockedFinal = String(cur[2] || "");
          var amtUser = parseFloat(p[5]);
          if (!isFinite(amtUser) || amtUser < 0 || amtUser > 100000000) {
            return { ok: false, error: "凭证金额不合法" };
          }
          if (p.length > 6) p[6] = lockedDiscount || "";
          if (p.length > 21) p[21] = lockedFinal || "";
          // 补贴比例/金额、审核结果由管理员审核时写入，用户编辑时清空
          if (p.length > 18) p[18] = "";
          if (p.length > 19) p[19] = "";
          if (p.length > 20) p[20] = "";
        }
        var sql = "UPDATE vouchers SET shop_name=?, shop_photo=?, order_photos=?, latitude=?, longitude=?, amount=?, discount=?, payment_method=?, remark=?, signature=?, reject_reason=?, platform=?, order_no=?, product_photo=?, shopping_photos=?, electric_category=?, electric_brand=?, electric_apply_amount=?, electric_subsidy_rate=?, electric_subsidy_amount=?, review_result=?, final_price=?, updated_at=? WHERE id=?";
        var r = await execTurso(sql, p);
        if (!r.ok) return { ok: false, error: "更新失败" };
        return { ok: true, affectedRowCount: 1 };
      } },
      "lottery.records_mine": { sql: "SELECT * FROM lottery_records WHERE user_id=? ORDER BY created_at DESC LIMIT 200", auth: "user", owner: 0 },
      "lottery.records_all": { sql: "SELECT * FROM lottery_records ORDER BY created_at DESC LIMIT 500", auth: "admin" },
      // 审核通过：同时把该凭证抽奖应得积分按幂等单号入账（积分不再由开奖接口直接发放）
      "vouchers.update_status": { auth: "admin", run: async function (p, sess) {
        var newStatus = String(p[0] || "");
        var reject = String(p[1] || "");
        var now = p[2];
        var id = String(p[3] || "");
        var cur = await dbOne("SELECT status FROM vouchers WHERE id=?", [id]);
        if (!cur) return { ok: false, error: "凭证不存在" };
        var prev = String(cur[0] || "");
        // 已结算的凭证不可再改状态，防止审核通过后二次篡改
        if (prev === "completed" && newStatus !== "completed") {
          return { ok: false, error: "交易已完成，状态不可再变更" };
        }
        var r = await execTurso("UPDATE vouchers SET status=?, reject_reason=COALESCE(NULLIF(?,''),reject_reason), updated_at=? WHERE id=?", [newStatus, reject, now, id]);
        if (!r.ok) return { ok: false, error: "更新失败" };
        var awarded = 0;
        if (newStatus === "approved") awarded = await awardVoucherLotteryPoints(id);
        logAudit("VOUCHER_STATUS", String(sess && sess.username || ""), "vouchers", id, prev + " → " + newStatus + (awarded ? ("，发放奖励 " + awarded + " 积分") : ""), "/db", "", "ok");
        return { ok: true, affectedRowCount: 1, awarded: awarded };
      } },
      "vouchers.update_status_electric": { auth: "admin", run: async function (p, sess) {
        var newStatus = String(p[0] || "");
        var reject = String(p[1] || "");
        var now = p[4];
        var id = String(p[5] || "");
        var cur = await dbOne("SELECT status FROM vouchers WHERE id=?", [id]);
        if (!cur) return { ok: false, error: "凭证不存在" };
        var prev = String(cur[0] || "");
        if (prev === "completed" && newStatus !== "completed") {
          return { ok: false, error: "交易已完成，状态不可再变更" };
        }
        var r = await execTurso("UPDATE vouchers SET status=?, reject_reason=COALESCE(NULLIF(?,''),reject_reason), electric_subsidy_rate=?, electric_subsidy_amount=?, updated_at=? WHERE id=?", [newStatus, reject, p[2], p[3], now, id]);
        if (!r.ok) return { ok: false, error: "更新失败" };
        var awarded = 0;
        if (newStatus === "approved") awarded = await awardVoucherLotteryPoints(id);
        logAudit("VOUCHER_STATUS", String(sess && sess.username || ""), "vouchers", id, prev + " → " + newStatus + "（电器补贴）" + (awarded ? ("，发放奖励 " + awarded + " 积分") : ""), "/db", "", "ok");
        return { ok: true, affectedRowCount: 1, awarded: awarded };
      } },
      "vouchers.update_fields": { auth: "admin", run: async function (p, sess) {
        var allowed = ["shop_name","shop_photo","order_photos","latitude","longitude","amount","discount","payment_method","remark","signature","reject_reason","platform","order_no","product_photo","shopping_photos","electric_category","electric_brand","electric_apply_amount","electric_subsidy_rate","electric_subsidy_amount","review_result","final_price","status","order_type","payment_status"];
        var id = String(p[0] || "");
        var fields = (p[1] && typeof p[1] === "object") ? p[1] : {};
        var before = fields.status !== undefined ? await dbOne("SELECT status FROM vouchers WHERE id=?", [id]) : null;
        var prevStatus = before ? String(before[0] || "") : "";
        var sets = [], vals = [];
        Object.keys(fields).forEach(function (k) {
          if (allowed.indexOf(k) > -1) { sets.push(k + "=?"); vals.push(fields[k] === undefined ? "" : fields[k]); }
        });
        if (sets.length === 0) return { ok: true, affectedRowCount: 0 };
        sets.push("updated_at=?"); vals.push(new Date().toISOString()); vals.push(id);
        var r = await execTurso("UPDATE vouchers SET " + sets.join(",") + " WHERE id=?", vals);
        if (!r.ok) return { ok: false, error: "更新失败" };
        var awarded = 0;
        // 通过「编辑字段」把状态改为审核通过时，同样按幂等单号发放抽奖积分
        if (String(fields.status || "") === "approved" && prevStatus !== "approved") awarded = await awardVoucherLotteryPoints(id);
        logAudit("VOUCHER_FIELDS_UPDATE", String(sess && sess.username || ""), "vouchers", id, "管理员修改凭证字段: " + Object.keys(fields).filter(function (k) { return allowed.indexOf(k) > -1; }).join(",") + (awarded ? ("，发放奖励 " + awarded + " 积分") : ""), "/db", "", "ok");
        return { ok: true, affectedRowCount: 1, awarded: awarded };
      } },
      // 等级字段只能由服务端业务逻辑累加，普通用户禁止直接调用
      "levels.increment": { auth: "admin", owner: 0, run: async function (p) {
        var columnMap = { exp: "exp", streak: "streak_days", totalVouchers: "total_vouchers", basicTickets: "basic_tickets", rareTickets: "rare_tickets" };
        var column = columnMap[String(p[1] || "")];
        if (!column) return { ok: false, error: "非法字段" };
        var delta = Number(p[2] || 0) || 0;
        var now = new Date().toISOString();
        var r = await execTurso("INSERT INTO user_levels (user_id, " + column + ", updated_at) VALUES (?,?,?) ON CONFLICT(user_id) DO UPDATE SET " + column + " = COALESCE(user_levels." + column + ",0) + ?, updated_at=?", [String(p[0] || ""), delta, now, delta, now]);
        if (!r.ok) return { ok: false, error: "更新失败" };
        return { ok: true };
      } },
      "reg.verify_password": { auth: "admin", run: async function (p) {
        var username = String(p[0] || "");
        var plain = String(p[1] || "");
        var q = await execTurso("SELECT password_hash, full_name FROM registrations WHERE username=? AND review_status='approved' LIMIT 1", [username]);
        var inner = q.data?.results?.[0]?.response?.result || q.data?.results?.[0]?.response?.results || q.data?.results?.[0];
        var rows = (inner && inner.rows) ? inner.rows : [];
        if (!rows.length) return { ok: true, valid: false, reason: "not_found" };
        var stored = String(rows[0][0] && typeof rows[0][0] === "object" ? rows[0][0].value : rows[0][0]);
        var fullName = String(rows[0][1] && typeof rows[0][1] === "object" ? rows[0][1].value : rows[0][1] || "");
        var vr = await verifyPasswordCloud(plain, stored, { kind: "user", username: username, pepper: PASSWORD_PEPPER });
        if (vr.ok && vr.needsUpgrade) {
          try {
            await execTurso("UPDATE registrations SET password_hash=? WHERE username=? AND review_status='approved'", [await hashPasswordCloud(plain, { pepper: PASSWORD_PEPPER }), username]);
          } catch (e) {}
        }
        return vr.ok ? { ok: true, valid: true, fullName: fullName } : { ok: true, valid: false, reason: "wrong_password" };
      } },
      "tickets.grant": { auth: "user", run: async function (p, sess) {
        var isAdmin = sess.role === "admin";
        var userId = String(p[0] || "");
        if (!isAdmin && sess.username !== userId) return { ok: false, error: "无权为他人发放抽奖券" };
        var count = parseInt(p[1], 10) || 1;
        var type = String(p[2] || "basic");
        var source = String(p[3] || "system");
        var now = new Date().toISOString();
        var expire = new Date(Date.now() + 30 * 24 * 3600 * 1000).toISOString();
        if (!isAdmin) {
          if (source === "daily_login") {
            // 按中国时区当天 0 点统计，避免 UTC 跨天导致同一天重复发放
            const cnNow = Date.now();
            const dayStart = new Date(cnNow - ((cnNow + 8 * 3600 * 1000) % (24 * 3600 * 1000))).toISOString();
            var c1 = await dbCount("SELECT COUNT(*) AS cnt FROM lottery_tickets WHERE user_id=? AND source='daily_login' AND created_at >= ?", [userId, dayStart]);
            if (c1 > 0) return { ok: true, granted: 0, reason: "今日抽奖券已发放" };
            count = Math.min(Math.max(count, 1), 3);
          } else if (source === "migrate") {
            var c2 = await dbCount("SELECT COUNT(*) AS cnt FROM lottery_tickets WHERE user_id=?", [userId]);
            if (c2 > 0) return { ok: true, granted: 0 };
            count = Math.min(Math.max(count, 1), 50);
          } else {
            return { ok: false, error: "无权发放抽奖券" };
          }
        } else {
          count = Math.min(Math.max(count, 1), 100);
        }
        for (var i = 0; i < count; i++) {
          var tid = "t_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8) + "_" + i;
          await execTurso("INSERT INTO lottery_tickets (id, user_id, ticket_type, source, status, expires_at, created_at) VALUES (?,?,?,?,'unused',?,?)", [tid, userId, type, source, expire, now]);
        }
        return { ok: true, granted: count };
      } }
    };

    async function dbCount(sql, params) {
      const q = await execTurso(sql, params);
      const inner = q.data?.results?.[0]?.response?.result || q.data?.results?.[0]?.response?.results || q.data?.results?.[0];
      const rows = (inner && inner.rows) ? inner.rows : [];
      if (!rows.length) return 0;
      const v = rows[0][0];
      return parseInt(String(v && typeof v === "object" ? v.value : v), 10) || 0;
    }

    async function dbVoucherOwner(id) {
      const q = await execTurso("SELECT user_id FROM vouchers WHERE id=?", [String(id)]);
      const inner = q.data?.results?.[0]?.response?.result || q.data?.results?.[0]?.response?.results || q.data?.results?.[0];
      const rows = (inner && inner.rows) ? inner.rows : [];
      if (!rows.length) return null;
      const v = rows[0][0];
      return String(v && typeof v === "object" ? v.value : v);
    }

    // 读取单行（自动 unwrap Turso 类型），不存在返回 null
    async function dbOne(sql, params) {
      const q = await execTurso(sql, params);
      const inner = q.data?.results?.[0]?.response?.result || q.data?.results?.[0]?.response?.results || q.data?.results?.[0];
      const rows = (inner && inner.rows) ? inner.rows : [];
      if (!rows.length) return null;
      return rows[0].map(function (v) { return (v && typeof v === "object" && "value" in v) ? v.value : v; });
    }

    // 读取多行（自动 unwrap Turso 类型），无数据返回 []
    async function dbAll(sql, params) {
      const q = await execTurso(sql, params);
      const inner = q.data?.results?.[0]?.response?.result || q.data?.results?.[0]?.response?.results || q.data?.results?.[0];
      const rows = (inner && inner.rows) ? inner.rows : [];
      return rows.map(function (r) {
        return r.map(function (v) { return (v && typeof v === "object" && "value" in v) ? v.value : v; });
      });
    }

    // 改密/换绑后回收旧凭证：管理员改他人密码→全部下线；用户改自己密码→保留当前会话，其余全部失效
    async function revokeUserSessions(username, sess) {
      const uid = String(username || "");
      if (!uid) return;
      try {
        if (sess && sess.role === "admin" && String(sess.username) !== uid) {
          await execTurso("DELETE FROM sessions WHERE username=?", [uid]);
          await execTurso("DELETE FROM oauth_tokens WHERE username=?", [uid]);
        } else if (sess && sess.token) {
          await execTurso("DELETE FROM sessions WHERE username=? AND token<>?", [uid, String(sess.token)]);
          await execTurso("DELETE FROM oauth_tokens WHERE username=? AND token<>?", [uid, String(sess.token)]);
        } else if (sess && sess.sid) {
          // 动作令牌只带会话摘要：找出摘要匹配的当前会话并保留，其余会话与 OAuth 凭证一并回收
          const keepTokens = [];
          const sq = await execTurso("SELECT token FROM sessions WHERE username=?", [uid]);
          const srows = sq.data?.results?.[0]?.response?.result?.rows || sq.data?.results?.[0]?.response?.results?.rows || [];
          for (const r of srows) {
            const t = String(r[0]?.value ?? r[0] ?? "");
            if (t && (await sha256Hex(t)).slice(0, 24) === String(sess.sid)) keepTokens.push(t);
          }
          const oq = await execTurso("SELECT token FROM oauth_tokens WHERE username=?", [uid]);
          const orows = oq.data?.results?.[0]?.response?.result?.rows || oq.data?.results?.[0]?.response?.results?.rows || [];
          for (const r of orows) {
            const t = String(r[0]?.value ?? r[0] ?? "");
            if (t && (await sha256Hex(t)).slice(0, 24) === String(sess.sid)) keepTokens.push(t);
          }
          if (keepTokens.length > 0) {
            const ph = keepTokens.map(function () { return "?"; }).join(",");
            await execTurso("DELETE FROM sessions WHERE username=? AND token NOT IN (" + ph + ")", [uid].concat(keepTokens));
            await execTurso("DELETE FROM oauth_tokens WHERE username=? AND token NOT IN (" + ph + ")", [uid].concat(keepTokens));
          } else {
            await execTurso("DELETE FROM sessions WHERE username=?", [uid]);
            await execTurso("DELETE FROM oauth_tokens WHERE username=?", [uid]);
          }
        } else {
          await execTurso("DELETE FROM sessions WHERE username=?", [uid]);
          await execTurso("DELETE FROM oauth_tokens WHERE username=?", [uid]);
        }
      } catch (e) {}
    }

    // ========== 访问控制：黑名单 / 白名单 / 维护 / 地区（全部服务端裁决） ==========
    async function getBlacklistInfo(username) {
      const cfg = accessConfig();
      const u = String(username || "");
      if (!u) return null;
      if (cfg.staticBlacklist.indexOf(u) > -1) return { reason: "", until: "" };
      let row = null;
      try { row = await dbOne("SELECT reason, until FROM blacklist WHERE username=? LIMIT 1", [u]); } catch (e) { row = null; }
      if (!row) return null;
      const until = String(row[1] || "");
      if (until && until !== "permanent") {
        const t = new Date(until).getTime();
        if (isFinite(t) && t <= Date.now()) return null; // 已到期自动解除
      }
      return { reason: String(row[0] || ""), until: until };
    }
    async function isWhitelistedUser(username) {
      const cfg = accessConfig();
      const u = String(username || "");
      if (!cfg.whitelistEnabled) return true;
      if (cfg.staticWhitelist.indexOf(u) > -1) return true;
      let row = null;
      try { row = await dbOne("SELECT username FROM whitelist WHERE username=? LIMIT 1", [u]); } catch (e) { row = null; }
      return !!row;
    }
    function isRegionRestricted(country) {
      const cfg = accessConfig();
      const cc = String(country || "").toUpperCase();
      return !!cc && cfg.regionRestrictedCountries.indexOf(cc) > -1;
    }
    async function evaluateAccess(username, role, country, opts) {
      const o = opts || {};
      if (role === "admin") return null; // 管理员不受维护/地区/名单限制
      const cfg = accessConfig();
      if (cfg.maintenance && !o.skipMaintenance) {
        return { status: 503, code: "MAINTENANCE", error: "网站正在维护中，请稍后访问" };
      }
      const cc = String(country || "").toUpperCase();
      if (cc && cfg.hardBlockedCountries.indexOf(cc) > -1) {
        return { status: 403, code: "GEO_BLOCKED", error: "我们暂不向您所在的国家或地区提供服务" };
      }
      const bl = await getBlacklistInfo(username);
      if (bl) {
        return { status: 403, code: "ACCOUNT_BLACKLISTED", error: "该账户已被列入黑名单，禁止登录。如有疑问请联系管理员。", reason: bl.reason, until: bl.until };
      }
      if (!(await isWhitelistedUser(username))) {
        return { status: 403, code: "ACCOUNT_NOT_WHITELISTED", error: "当前为白名单模式，您的账户未在白名单中，暂时无法登录。" };
      }
      return null;
    }
    async function createSessionRecord(username, role, ip, ua) {
      const token = "sess_" + (crypto.randomUUID ? crypto.randomUUID().replace(/-/g, "") : Date.now().toString(36) + Math.random().toString(36).slice(2, 18));
      const expiresAt = new Date(Date.now() + 7 * 24 * 3600 * 1000).toISOString();
      const nowIso = new Date().toISOString();
      await execTurso("INSERT OR REPLACE INTO sessions (token, username, role, created_at, expires_at, ip, ua) VALUES (?,?,?,?,?,?,?)",
        [token, String(username), String(role || "user"), nowIso, expiresAt, ip || "", ua || ""]);
      let actionIssued = null;
      try {
        actionIssued = await issueActionToken({ username: String(username), role: String(role || "user"), sessionToken: token });
      } catch (e) {}
      return { token: token, expiresAt: expiresAt, actionIssued: actionIssued };
    }
    async function issueRegionContinueToken(username) {
      const rt = "regack_" + (crypto.randomUUID ? crypto.randomUUID().replace(/-/g, "") : Date.now().toString(36) + Math.random().toString(36).slice(2, 18));
      const now = new Date().toISOString();
      const expiresAt = new Date(Date.now() + 10 * 60 * 1000).toISOString();
      await execTurso(
        "INSERT OR REPLACE INTO oauth_tokens (token, username, oauth_id, provider, created_at, expires_at) VALUES (?,?,?,?,?,?)",
        [rt, String(username), "", "region_ack", now, expiresAt]
      );
      return rt;
    }

    // 凭证审核通过后发放该凭证的抽奖积分：以 voucher_review_<凭证ID> 作为幂等单号，重复审核不会重复入账
    async function awardVoucherLotteryPoints(voucherId) {
      try {
        // 兼容旧版本：开奖时已直接入账过 lottery_<凭证ID> 的不再补发
        const legacy = await dbCount("SELECT COUNT(*) AS cnt FROM ledger WHERE biz_no=?", ["lottery_" + String(voucherId)]);
        if (legacy > 0) return 0;
        const drow = await dbOne("SELECT points, user_id FROM lottery_draws WHERE voucher_id=? LIMIT 1", [String(voucherId)]);
        if (!drow) return 0;
        const pts = Math.max(0, Math.min(100000, parseInt(drow[0], 10) || 0));
        const uid = String(drow[1] || "");
        if (!uid || pts <= 0) return 0;
        const bizNo = "voucher_review_" + String(voucherId);
        const now = new Date().toISOString();
        const lid = "ld_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
        const mkArg = (v) => ({ type: "text", value: String(v) });
        const requests = [
          { type: "execute", stmt: { sql: "INSERT INTO ledger (id,biz_no,user_id,amount,balance_after,reason,ref_id,operator,created_at) SELECT ?,?,?,?,(SELECT COALESCE(points,0) FROM users WHERE id=?)+?,?,?,?,? WHERE NOT EXISTS (SELECT 1 FROM ledger WHERE biz_no=?)", args: [lid, bizNo, uid, pts, uid, pts, "凭证审核通过·抽奖奖励", "voucher_review", "engine", now, bizNo].map(mkArg) } },
          { type: "execute", stmt: { sql: "UPDATE users SET points=MAX(0,(SELECT COALESCE(SUM(amount),0) FROM ledger WHERE user_id=?)), updated_at=? WHERE id=? AND EXISTS (SELECT 1 FROM ledger WHERE biz_no=?)", args: [uid, now, uid, bizNo].map(mkArg) } }
        ];
        const r = await fetch(TURSO_API, { method: "POST", headers: { Authorization: "Bearer " + TURSO_TOKEN, "Content-Type": "application/json" }, body: JSON.stringify({ requests }) });
        if (!r.ok) return 0;
        logAudit("VOUCHER_LOTTERY_AWARD", "engine", "vouchers", String(voucherId), "审核通过发放抽奖奖励 " + pts + " 积分", "/db", bizNo, "ok");
        return pts;
      } catch (e) {
        return 0;
      }
    }

    // ========== 具名数据库接口（客户端只传 op 名，不接触 SQL） ==========
    if (path === "/db" && req.method === "POST") {
      const body = await bodyJson();
      const opName = String(body.op || "");
      const params = Array.isArray(body.params) ? body.params : [];
      const def = DB_OPS[opName];
      if (!def) return jsonResponse({ error: "未知操作" }, 400);
      // 动作名必须与签名中的 action 一致（db:<op>），防止拿 A 动作的签名去调 B 操作
      if (_verifiedAction && _verifiedAction.action !== ("db:" + opName)) {
        return jsonResponse({ error: "动作与请求签名不匹配", code: "ACTION_MISMATCH" }, 403);
      }
      if (params.length > 40) return jsonResponse({ error: "参数过多" }, 400);
      for (let pi = 0; pi < params.length; pi++) {
        const pv = params[pi] === undefined ? "" : params[pi];
        if (String(pv).length > 500000) return jsonResponse({ error: "参数过大" }, 413);
      }
      let sess = { username: "", role: "anon" };
      if (def.auth !== "public") {
        const s = await requireSession();
        if (s.error) {
          logAudit("DB_UNAUTHORIZED", opName, "", "", s.error, "/db", "", "blocked");
          return jsonResponse({
            error: "未登录或会话已失效，请重新登录",
            code: s.code || "ACTION_REQUIRED",
            tokenExpired: s.code === "ACTION_TOKEN_EXPIRED" || s.code === "ACTION_TOKEN_INVALID"
          }, 401);
        }
        sess = s;
        if (def.auth === "admin" && s.role !== "admin") {
          logAudit("DB_FORBIDDEN", s.username, "", "", "非管理员调用 " + opName, "/db", "", "blocked");
          return jsonResponse({ error: "无权执行该操作" }, 403);
        }
      } else if (def.optionalAuth) {
        // 匿名留言板等场景：带动作信封按签名身份，否则按匿名通道身份
        if (_verifiedAction && _verifiedAction.sess) sess = _verifiedAction.sess;
      }
      if (sess.role === "anon" && def.anonRewrite) {
        Object.keys(def.anonRewrite).forEach(function (k) { params[Number(k)] = def.anonRewrite[k]; });
      }
      if (sess.role !== "admin" && def.forceSenderForUser) {
        params[2] = "user";
      }
      // 口令类参数在写库前统一做慢哈希（把前端传来的 sha256$ 摘要再套 PBKDF2）
      if (def.kdfParams && Array.isArray(def.kdfParams)) {
        for (let ki = 0; ki < def.kdfParams.length; ki++) {
          const idx = def.kdfParams[ki];
          const v = String(params[idx] == null ? "" : params[idx]);
          if (v.startsWith("sha256$")) params[idx] = await pbkdf2Hash(v, { pepper: PASSWORD_PEPPER, iterations: 20000 });
        }
      }
      // 用户名白名单：从源头切断“用户名带引号 → 后台表格属性注入 XSS”
      if (def.usernameParam !== undefined && sess.role !== "admin") {
        const un = String(params[def.usernameParam] == null ? "" : params[def.usernameParam]);
        if (un && un !== "匿名" && !isValidUsername(un)) {
          return jsonResponse({ error: "用户名只能包含中文、字母、数字、下划线、短横，长度 2-20" }, 400);
        }
      }
      if (sess.role !== "admin") {
        if (def.owner !== undefined) {
          const ownerVal = String(params[def.owner] === undefined ? "" : params[def.owner]);
          // 匿名访客通道：旧共享「匿名」频道兼容保留；新访客使用本机独立地址 访客_<随机十六进制>，
          // 每个设备的对话互相隔离（管理员仍可在后台看到全部访客会话）。
          const isGuestChannel = def.allowAnonChannel && /^访客_[a-f0-9]{16,32}$/.test(ownerVal);
          const anonOk = sess.role === "anon" && (ownerVal === "匿名" || isGuestChannel);
          // 匿名留言板：登录用户也可使用共享「匿名」频道或本机访客地址（随机地址本身即访问凭证）
          const sharedAnonOk = def.allowAnonChannel && (ownerVal === "匿名" || isGuestChannel);
          if (!anonOk && !sharedAnonOk && ownerVal !== String(sess.username)) {
            logAudit("DB_FORBIDDEN_OWNER", sess.username, "", "", "越权访问 " + opName, "/db", "", "blocked");
            return jsonResponse({ error: "无权访问他人数据" }, 403);
          }
        }
        if (def.voucher !== undefined) {
          const vIdx = def.voucher === -1 ? params.length - 1 : def.voucher;
          const owner = await dbVoucherOwner(params[vIdx]);
          if (owner === null || owner !== String(sess.username)) {
            logAudit("DB_FORBIDDEN_VOUCHER", sess.username, "vouchers", String(params[vIdx] || ""), "越权操作凭证 " + opName, "/db", "", "blocked");
            return jsonResponse({ error: "无权操作该凭证" }, 403);
          }
        }
        // 新建凭证时若 id 已存在，禁止覆盖他人凭证（INSERT OR REPLACE 防越权改写）
        if (def.createGuard) {
          const existOwner = await dbVoucherOwner(params[0]);
          if (existOwner !== null && existOwner !== String(sess.username)) {
            logAudit("DB_FORBIDDEN_CREATE", sess.username, "vouchers", String(params[0] || ""), "试图覆盖他人凭证 " + opName, "/db", "", "blocked");
            return jsonResponse({ error: "该凭证编号已被占用" }, 403);
          }
          // 普通用户新建凭证只能进入待审核：归属、金额、折扣、补贴、审核结果、最终价、状态全部由服务端裁决
          if (sess.role !== "admin") {
            if (params.length > 1) params[1] = String(sess.username);
            const amtNum = parseFloat(params[5]);
            if (!isFinite(amtNum) || amtNum < 0 || amtNum > 100000000) {
              return jsonResponse({ error: "凭证金额不合法" }, 400);
            }
            params[5] = String(amtNum);
            if (params.length > 6) params[6] = "";
            if (params.length > 11) params[11] = "";
            if (params.length > 19) params[19] = "";
            if (params.length > 20) params[20] = "";
            if (params.length > 21) params[21] = "";
            if (params.length > 22) params[22] = "";
            if (params.length > 24) params[24] = "待审核";
            if (params.length > 26) params[26] = "pending";
            const nowIso = new Date().toISOString();
            if (params.length > 27) params[27] = nowIso;
            if (params.length > 28) params[28] = nowIso;
            // 每日建券上限：防止脚本批量创建凭证后逐张抽奖刷积分
            if (def.dailyCreateLimit) {
              const cnNow = Date.now();
              const dayStart = new Date(cnNow - ((cnNow + 8 * 3600 * 1000) % (24 * 3600 * 1000))).toISOString();
              const createdToday = await dbCount("SELECT COUNT(*) AS cnt FROM vouchers WHERE user_id=? AND created_at>=?", [String(sess.username), dayStart]);
              if (createdToday >= def.dailyCreateLimit) {
                logAudit("DB_CREATE_LIMIT", sess.username, "vouchers", "", "每日建券超限 " + opName, "/db", "", "blocked");
                return jsonResponse({ error: "今日创建凭证数量已达上限，请明天再试" }, 429);
              }
            }
          }
        }
      }
      try {
        if (typeof def.run === "function") {
          const out = await def.run(params, sess);
          return jsonResponse(out || { ok: true });
        }
        try { assertSqlSafe(def.sql); } catch (e) {
          return jsonResponse({ error: "操作定义异常: " + e.message }, 500);
        }
        const { ok: tursoOk, status: tursoStatus, data } = await execTurso(def.sql, params);
        if (!tursoOk) throw new Error("数据库返回异常 HTTP " + tursoStatus);
        const result = data.results?.[0];
        if (!result) throw new Error("数据库返回空结果");
        if (result.type === "error") throw new Error(result.error?.message || "数据库执行错误");
        const inner = result.response?.result || result.response?.results || result;
        if (/^\s*SELECT\b/i.test(def.sql)) {
          const { columns, rows } = unwrapTurso(inner.cols || inner.columns, inner.rows);
          const etagScope = "db:" + opName + ":" + String(sess.username || "") + ":" + String(sess.role || "");
          if (Array.isArray(def.strip) && def.strip.length) {
            const keep = [];
            const keepIdx = [];
            columns.forEach(function (c, ci) {
              if (def.strip.indexOf(c) === -1) { keep.push(c); keepIdx.push(ci); }
            });
            const masked = rows.map(function (r) { return keepIdx.map(function (ci) { return r[ci]; }); });
            return etagResponse({ ok: true, columns: keep, rows: masked, rowCount: masked.length }, etagScope);
          }
          return etagResponse({ ok: true, columns: columns, rows: rows, rowCount: rows.length }, etagScope);
        }
        return jsonResponse({ ok: true, affectedRowCount: inner.rows_affected ?? inner.row_count ?? inner.rows_written ?? 0 });
      } catch (e) {
        logAudit("DB_ERROR", opName, "", "", String(e && e.message || e).slice(0, 200), "/db", "", "fail");
        // 不向前端泄露 SQL/表结构等内部错误细节，排障信息只进审计日志
        return jsonResponse({ error: "操作失败，请稍后重试" }, 400);
      }
    }

    // ========== SQL 透传（仅管理员后台使用） ==========
    if (path === "/sql" && req.method === "POST") {
      const _badSqlAct = verifyActionName("sql:admin");
      if (_badSqlAct) return jsonResponse({ error: _badSqlAct.error, code: _badSqlAct.code }, 401);
      const body = await bodyJson();
      const { sql, params } = body;
      const op = String(body.operator || "anonymous").slice(0, 60);

      if (!sql) {
        return jsonResponse({ error: "缺少 sql 参数" }, 400);
      }

      // 鉴权：/sql 仅保留给管理员后台（普通用户所有读写已迁移到 /db 具名接口）
      const sqlSess = await requireSession();
      if (sqlSess.error) {
        logAudit("SQL_UNAUTHORIZED", op, "", "", sqlSess.error + " | " + String(sql).slice(0, 80), "/sql", "", "blocked");
        return jsonResponse({ error: "未登录或会话已失效，请重新登录" }, 401);
      }
      if (sqlSess.role !== "admin") {
        logAudit("SQL_FORBIDDEN", sqlSess.username, "", "", "非管理员调用通用 SQL：" + String(sql).slice(0, 80), "/sql", "", "blocked");
        return jsonResponse({ error: "通用 SQL 通道仅限管理员" }, 403);
      }

      // 安全校验：危险语句 / 多语句 / 全表修改 / 非法表名一律拒绝（拦截行为记日志）
      try {
        assertSqlSafe(sql);
      } catch (e) {
        logAudit("SQL_BLOCKED", op, "", "", e.message, "/sql", "", "blocked");
        return jsonResponse({ error: "SQL 安全校验失败: " + e.message }, 403);
      }

      const sqlKind = sql.trim().replace(/\s+/g, " ").substring(0, 100);
      const { ok: tursoOk, status: tursoStatus, data } = await execTurso(sql, params);

      if (!tursoOk) {
        logAudit("SQL_ERROR", op, "", "", "HTTP " + tursoStatus + " " + sqlKind, "/sql", "", "fail");
        throw new Error(`Turso HTTP ${tursoStatus}: ${JSON.stringify(data).substring(0, 300)}`);
      }
      logAudit("SQL_EXEC", op, "", "", sqlKind, "/sql", "", "ok");

      const result = data.results?.[0];
      if (!result) throw new Error("Turso 返回空结果");
      if (result.type === "error") throw new Error(result.error?.message || "Turso 执行错误");

      const isQuery = sql.trim().toUpperCase().startsWith("SELECT") ||
        sql.trim().toUpperCase().startsWith("PRAGMA");

      if (isQuery) {
        const inner = result.response?.result || result.response?.results || result;
        const { columns, rows } = unwrapTurso(inner.cols || inner.columns, inner.rows);
        return jsonResponse({
          ok: true,
          columns: columns,
          rows: rows,
          rowCount: rows.length
        });
      } else {
        const inner = result.response?.result || result.response?.results || result;
        return jsonResponse({
          ok: true,
          affectedRowCount: inner.rows_affected ?? inner.row_count ?? inner.rows_written ?? 0,
          lastInsertRowid: inner.last_insert_rowid || result.last_insert_rowid || null
        });
      }
    }

    // ========== 登录（服务端口令校验 + HttpOnly 会话 Cookie） ==========
    if (path === "/login" && req.method === "POST") {
      const body = await bodyJson();
      const username = body && body.username;
      const roleInput = body && body.role;
      const plainPassword = body && typeof body.password === "string" ? body.password : "";
      const legacyPasswordHash = body && typeof body.passwordHash === "string" ? body.passwordHash : "";
      if (!username || typeof username !== "string" || username.length > 50) {
        return jsonResponse({ error: "缺少合法 username", code: "MISSING_USERNAME" }, 400);
      }
      const isAdmin = String(roleInput || "") === "admin";
      const { ip, ua } = getClientInfo();
      const loginKey = String(ip || "unknown") + "|" + String(username).toLowerCase();
      const maxFails = isAdmin ? 5 : 8;
      const cookieMode = String(req.headers.get("x-session-mode") || "").toLowerCase() === "cookie";
      const cfg = accessConfig();
      const country = isAdmin ? "" : await resolveCountryCode(req).catch(function () { return "UNKNOWN"; });

      if (!isAdmin) {
        if (cfg.maintenance) {
          return jsonResponse({ error: "网站正在维护中，请稍后访问", code: "MAINTENANCE" }, 503);
        }
        if (country && cfg.hardBlockedCountries.indexOf(String(country).toUpperCase()) > -1) {
          return jsonResponse({ error: "我们暂不向您所在的国家或地区提供服务", code: "GEO_BLOCKED", country: country }, 403);
        }
      }

      // 登录失败限流（服务端内存 + 数据库跨实例）：只统计失败，成功即清零
      if (loginBlocked(loginKey, maxFails)) {
        logAudit("LOGIN_RATE_LIMIT", username, "sessions", "", "登录失败次数过多被临时锁定", "/login", "", "blocked");
        return jsonResponse({ error: "登录失败次数过多，请 15 分钟后再试", locked: true, retryAfter: 900, code: "LOGIN_LOCKED" }, 429);
      }
      if (await guardRatePeek("loginfail:" + loginKey, maxFails, 900)) {
        logAudit("LOGIN_LOCKED_DB", username, "sessions", "", "账号维度跨实例失败限流", "/login", "", "blocked");
        return jsonResponse({ error: "登录失败次数过多，请 15 分钟后再试", locked: true, retryAfter: 900, code: "LOGIN_LOCKED" }, 429);
      }

      if (!isAdmin) {
        const tsr = await verifyTurnstile(body.turnstileToken, ip);
        if (!tsr.ok) {
          logAudit("LOGIN_TURNSTILE_FAILED", username, "sessions", "", tsr.error || "人机验证失败", "/login", "", "fail");
          return jsonResponse({ error: tsr.error, code: "TURNSTILE_FAILED", turnstileFailed: !tsr.unavailable }, tsr.unavailable ? 503 : 403);
        }
      }

      if (!plainPassword && !legacyPasswordHash) {
        return jsonResponse({ error: "请输入密码", code: "MISSING_PASSWORD" }, 400);
      }

      let valid = false;
      let needsUpgrade = false;
      let dbUser = null;
      if (isAdmin) {
        const q = await execTurso("SELECT id, password_hash FROM users WHERE id='admin' AND is_admin=1", []);
        const rows = q.data?.results?.[0]?.response?.result?.rows || q.data?.results?.[0]?.response?.results?.rows || [];
        if (rows.length > 0) {
          const stored = String(rows[0][1]?.value ?? rows[0][1] ?? "");
          if (plainPassword) {
            const vr = await verifyPasswordCloud(plainPassword, stored, { kind: "admin", pepper: PASSWORD_PEPPER });
            valid = vr.ok; needsUpgrade = vr.needsUpgrade;
          } else if (legacyPasswordHash) {
            // 兼容旧缓存页面：旧前端发送 64 位摘要，仍按旧逻辑校验但不回写升级
            if (stored.indexOf("pbkdf2$") === 0) {
              const vr = await verifyPasswordHash(legacyPasswordHash, stored, {});
              valid = vr.ok;
            } else {
              valid = timingSafeEqual(stored, legacyPasswordHash);
            }
          }
        }
        dbUser = { username: "admin", role: "admin" };
      } else {
        let q = await execTurso("SELECT username, password_hash FROM registrations WHERE username=? AND review_status='approved' LIMIT 1", [username]);
        let rows = q.data?.results?.[0]?.response?.result?.rows || q.data?.results?.[0]?.response?.results?.rows || [];
        if (rows.length === 0 && username.indexOf("@") > 0) {
          q = await execTurso("SELECT username, password_hash FROM registrations WHERE oauth_id=? AND review_status='approved' LIMIT 1", [username.toLowerCase()]);
          rows = q.data?.results?.[0]?.response?.result?.rows || q.data?.results?.[0]?.response?.results?.rows || [];
        }
        if (rows.length > 0) {
          const stored = String(rows[0][1]?.value ?? rows[0][1] ?? "");
          const realName = String(rows[0][0]?.value || username);
          if (plainPassword) {
            const vr = await verifyPasswordCloud(plainPassword, stored, { kind: "user", username: realName, pepper: PASSWORD_PEPPER });
            valid = vr.ok; needsUpgrade = vr.needsUpgrade;
          } else if (legacyPasswordHash.indexOf("sha256$") === 0) {
            if (stored.indexOf("pbkdf2$") === 0) {
              const vr = await verifyPasswordHash(legacyPasswordHash, stored, { iterations: 20000 });
              valid = vr.ok;
            } else {
              valid = timingSafeEqual(stored, legacyPasswordHash);
            }
          }
          dbUser = { username: realName, role: "user" };
        }
      }

      if (!valid) {
        const fails = noteLoginFail(loginKey);
        try { await guardRate("loginfail:" + loginKey, maxFails, 900); } catch (e) {}
        logAudit("LOGIN_FAILED", username, "sessions", "", "登录失败（密码错误或用户不存在）", "/login", "", "fail");
        const remaining = Math.max(0, maxFails - fails);
        const lockedNow = remaining <= 0;
        return jsonResponse({
          error: lockedNow ? "登录失败次数过多，请 15 分钟后再试" : ("用户名或密码错误，还可尝试 " + remaining + " 次"),
          locked: lockedNow, retryAfter: lockedNow ? 900 : 0, remaining: remaining,
          code: lockedNow ? "LOGIN_LOCKED" : "INVALID_CREDENTIALS"
        }, lockedNow ? 429 : 401);
      }
      clearLoginFail(loginKey);
      try { await execTurso("DELETE FROM rate_limits WHERE key=?", ["loginfail:" + loginKey]); } catch (e) {}

      // 口令透明升级为新格式（明文 PBKDF2）
      if (needsUpgrade && plainPassword) {
        try {
          const up = await hashPasswordCloud(plainPassword, { pepper: PASSWORD_PEPPER });
          if (isAdmin) {
            await execTurso("UPDATE users SET password_hash=?, updated_at=? WHERE id='admin'", [up, new Date().toISOString()]);
          } else {
            await execTurso("UPDATE registrations SET password_hash=? WHERE username=?", [up, dbUser.username]);
            await execTurso("UPDATE users SET password_hash=? WHERE id=?", [up, dbUser.username]);
          }
          logAudit("PASSWORD_UPGRADED", dbUser.username, "users", dbUser.username, "登录时透明升级口令哈希为服务端 PBKDF2", "/login", "", "ok");
        } catch (e) {}
      }

      // 访问控制（黑名单 / 白名单 / 维护 / 地区硬拦截，全部后端裁决）
      const deny = await evaluateAccess(dbUser.username, dbUser.role, country, {});
      if (deny) {
        logAudit("LOGIN_DENIED", dbUser.username, "users", dbUser.username, deny.code + " " + (deny.error || ""), "/login", "", "blocked");
        return jsonResponse({ error: deny.error, code: deny.code, reason: deny.reason || "" }, deny.status);
      }

      // 地区限制：不直接建会话，签发短时“已知晓”凭证；前端展示提示页后由后端换会话
      if (!isAdmin && isRegionRestricted(country) && !(body && body.regionAcknowledged === true)) {
        let regionToken = "";
        try { regionToken = await issueRegionContinueToken(dbUser.username); } catch (e) {}
        if (!regionToken) return jsonResponse({ error: "登录失败，请稍后重试", code: "SERVER_ERROR" }, 500);
        logAudit("LOGIN_REGION_NOTICE", dbUser.username, "users", dbUser.username, "地区提示待确认 " + String(country), "/login", "", "ok");
        return jsonResponse({
          error: "根据服务规则，我们目前暂不向您所在地区提供服务；如仍要继续登录，请在提示页确认。",
          code: "REGION_RESTRICTED", regionRestricted: true, country: country, regionToken: regionToken
        }, 403);
      }

      const session = await createSessionRecord(dbUser.username, dbUser.role, ip, ua);

      let emailOk = true;
      if (!isAdmin) {
        const eq = await execTurso("SELECT email FROM users WHERE id=? AND email IS NOT NULL AND email != '' LIMIT 1", [dbUser.username]);
        const erows = eq.data?.results?.[0]?.response?.result?.rows || eq.data?.results?.[0]?.response?.results?.rows || [];
        if (erows.length === 0) emailOk = false;
      }

      const actionIssued = session.actionIssued;
      const respHeaders = cookieMode ? { "Set-Cookie": sessionCookieHeader(dbUser.role, session.token, 7 * 24 * 3600) } : {};
      logAudit("LOGIN_SUCCESS", dbUser.username, "sessions", cookieMode ? "[cookie]" : session.token, "登录成功（" + dbUser.role + "）" + (emailOk ? "" : " [需绑定邮箱]") + (isRegionRestricted(country) ? " [" + country + "]" : ""), "/login", "", "ok");
      const respBody = {
        ok: true, username: dbUser.username, role: dbUser.role,
        emailBindingRequired: !emailOk,
        regionRestricted: false,
        country: country || "",
        cookieMode: cookieMode,
        actionToken: actionIssued ? actionIssued.token : "",
        actionExpiresAt: actionIssued ? actionIssued.expiresAt : "",
        actionExpiresIn: actionIssued ? actionIssued.expiresIn : 0,
        userHash: actionIssued ? actionIssued.userHash : "",
        token: session.token,
        expiresAt: session.expiresAt
      };
      return jsonResponse(respBody, 200, respHeaders);
    }

    // ========== 地区提示确认后继续登录（一次性凭证 → 会话 Cookie） ==========
    if (path === "/login/region-continue" && req.method === "POST") {
      const body = await bodyJson();
      const rt = String((body && body.regionToken) || "");
      if (!rt || !/^regack_[a-f0-9]+$/.test(rt)) return jsonResponse({ error: "缺少有效的地区确认凭证", code: "REGION_TOKEN_INVALID" }, 400);
      const row = await dbOne("SELECT username, expires_at FROM oauth_tokens WHERE token=? AND provider='region_ack' LIMIT 1", [rt]);
      if (!row) return jsonResponse({ error: "地区确认凭证无效或已过期，请重新登录", code: "REGION_TOKEN_INVALID" }, 401);
      const expMs = new Date(String(row[1] || "")).getTime();
      await execTurso("DELETE FROM oauth_tokens WHERE token=? AND provider='region_ack'", [rt]);
      if (!expMs || isNaN(expMs) || expMs < Date.now()) return jsonResponse({ error: "地区确认凭证已过期，请重新登录", code: "REGION_TOKEN_EXPIRED" }, 401);
      const uname = String(row[0] || "");
      const urow = await dbOne("SELECT username, review_status FROM registrations WHERE username=? AND review_status='approved' LIMIT 1", [uname]);
      if (!urow) return jsonResponse({ error: "账户不存在或未通过审核", code: "ACCOUNT_INVALID" }, 403);
      const cfg2 = accessConfig();
      const country2 = await resolveCountryCode(req).catch(function () { return "UNKNOWN"; });
      if (cfg2.maintenance) return jsonResponse({ error: "网站正在维护中，请稍后访问", code: "MAINTENANCE" }, 503);
      if (country2 && cfg2.hardBlockedCountries.indexOf(String(country2).toUpperCase()) > -1) return jsonResponse({ error: "我们暂不向您所在的国家或地区提供服务", code: "GEO_BLOCKED" }, 403);
      const deny2 = await evaluateAccess(uname, "user", country2, {});
      if (deny2) return jsonResponse({ error: deny2.error, code: deny2.code }, deny2.status);
      const { ip: ip2, ua: ua2 } = getClientInfo();
      const session2 = await createSessionRecord(uname, "user", ip2, ua2);
      const eq2 = await execTurso("SELECT email FROM users WHERE id=? AND email IS NOT NULL AND email != '' LIMIT 1", [uname]);
      const erows2 = eq2.data?.results?.[0]?.response?.result?.rows || eq2.data?.results?.[0]?.response?.results?.rows || [];
      const emailOk2 = erows2.length > 0;
      logAudit("LOGIN_SUCCESS", uname, "sessions", "[cookie/region]", "地区提示确认后登录成功", "/login/region-continue", "", "ok");
      return jsonResponse({
        ok: true, username: uname, role: "user", emailBindingRequired: !emailOk2, regionRestricted: false, country: country2 || "",
        actionToken: session2.actionIssued ? session2.actionIssued.token : "",
        actionExpiresAt: session2.actionIssued ? session2.actionIssued.expiresAt : "",
        actionExpiresIn: session2.actionIssued ? session2.actionIssued.expiresIn : 0,
        userHash: session2.actionIssued ? session2.actionIssued.userHash : "",
        token: session2.token,
        expiresAt: session2.expiresAt
      }, 200, { "Set-Cookie": sessionCookieHeader("user", session2.token, 7 * 24 * 3600) });
    }

    // ========== 退出登录（清除服务端会话与 HttpOnly Cookie） ==========
    if (path === "/logout" && req.method === "POST") {
      const ct = String(req.headers.get("content-type") || "");
      if (ct.indexOf("application/json") === -1) return jsonResponse({ error: "请求格式错误" }, 415);
      const kindHeader = String(req.headers.get("x-session-kind") || "").toLowerCase();
      let logoutSess = null;
      try { logoutSess = await requireSessionHeader(); } catch (e) { logoutSess = null; }
      if (logoutSess && logoutSess.token) {
        try { await execTurso("DELETE FROM sessions WHERE token=?", [logoutSess.token]); } catch (e) {}
        try { await execTurso("DELETE FROM oauth_tokens WHERE token=?", [logoutSess.token]); } catch (e) {}
      }
      const cookies = requestCookies();
      const extra = {};
      if (kindHeader === "admin" || cookies["__Host-jit_admin_sid"] || cookies["jit_admin_sid"]) extra["Set-Cookie"] = clearSessionCookieHeader("admin");
      else extra["Set-Cookie"] = clearSessionCookieHeader("user");
      return jsonResponse({ ok: true }, 200, extra);
    }

    // ========== OAuth / 邮箱魔法链接 token 一次性兑换为 HttpOnly 会话 ==========
    if (path === "/oauth/exchange" && req.method === "POST") {
      const body = await bodyJson();
      const ot = String((body && body.token) || "").trim();
      if (!ot) return jsonResponse({ error: "缺少登录凭证" }, 400);
      const row = await dbOne("SELECT username, expires_at FROM oauth_tokens WHERE token=? LIMIT 1", [ot]);
      if (!row) return jsonResponse({ error: "登录凭证无效或已使用，请重新登录" }, 401);
      await execTurso("DELETE FROM oauth_tokens WHERE token=?", [ot]);
      const expRaw = String(row[1] || "");
      let expMs = /^\d+$/.test(expRaw) ? Number(expRaw) : new Date(expRaw).getTime();
      if (isFinite(expMs) && expMs > 0 && expMs <= Date.now()) {
        return jsonResponse({ error: "登录凭证已过期，请重新登录" }, 401);
      }
      const uname = String(row[0] || "");
      const urow = await dbOne("SELECT username, review_status FROM registrations WHERE username=? AND review_status='approved' LIMIT 1", [uname]);
      if (!urow) return jsonResponse({ error: "账户不存在或未通过审核" }, 403);
      const ocfg = accessConfig();
      const ocountry = await resolveCountryCode(req).catch(function () { return "UNKNOWN"; });
      const odeny = await evaluateAccess(uname, "user", ocountry, {});
      if (odeny) return jsonResponse({ error: odeny.error, code: odeny.code }, odeny.status);
      if (isRegionRestricted(ocountry) && !(body && body.regionAcknowledged === true)) {
        let ort = "";
        try { ort = await issueRegionContinueToken(uname); } catch (e) {}
        if (!ort) return jsonResponse({ error: "登录失败，请稍后重试" }, 500);
        return jsonResponse({
          ok: false, code: "REGION_RESTRICTED", regionRestricted: true, country: ocountry, regionToken: ort,
          error: "根据服务规则，我们目前暂不向您所在地区提供服务；如仍要继续登录，请在提示页确认。"
        }, 403);
      }
      const ocookies = getClientInfo();
      const osess = await createSessionRecord(uname, "user", ocookies.ip, ocookies.ua);
      const oeq = await execTurso("SELECT email FROM users WHERE id=? AND email IS NOT NULL AND email != '' LIMIT 1", [uname]);
      const oerows = oeq.data?.results?.[0]?.response?.result?.rows || oeq.data?.results?.[0]?.response?.results?.rows || [];
      logAudit("OAUTH_EXCHANGE", uname, "sessions", "[cookie]", "OAuth/邮箱凭证兑换会话成功", "/oauth/exchange", "", "ok");
      return jsonResponse({
        ok: true, username: uname, role: "user", emailBindingRequired: oerows.length === 0, regionRestricted: false, country: ocountry || "",
        actionToken: osess.actionIssued ? osess.actionIssued.token : "",
        actionExpiresAt: osess.actionIssued ? osess.actionIssued.expiresAt : "",
        actionExpiresIn: osess.actionIssued ? osess.actionIssued.expiresIn : 0,
        userHash: osess.actionIssued ? osess.actionIssued.userHash : ""
      }, 200, { "Set-Cookie": sessionCookieHeader("user", osess.token, 7 * 24 * 3600) });
    }

    // ========== 管理员重置密码（仅管理员会话；前端不再持有任何哈希盐） ==========
    if (path === "/admin/reset-password" && req.method === "POST") {
      const badRp = verifyActionName("api:admin/reset-password");
      if (badRp) return jsonResponse({ error: badRp.error, code: badRp.code }, 401);
      const rpSess = await requireSession();
      if (rpSess.error) return jsonResponse({ error: "未登录或会话已失效，请重新登录" }, 401);
      if (rpSess.role !== "admin") return jsonResponse({ error: "无权操作" }, 403);
      const body = await bodyJson();
      const newPassword = String((body && body.newPassword) || "");
      if (newPassword.length < 8 || newPassword.length > 128) {
        return jsonResponse({ error: "新密码长度需为 8-128 位" }, 400);
      }
      try {
        const newHash = await hashPasswordCloud(newPassword, { pepper: PASSWORD_PEPPER });
        await execTurso("UPDATE users SET password_hash=?, updated_at=? WHERE id='admin' AND is_admin=1", [newHash, new Date().toISOString()]);
        await revokeUserSessions("admin", rpSess);
        logAudit("ADMIN_PASSWORD_RESET", "admin", "users", "admin", "管理员重置自身密码", "/admin/reset-password", "", "ok");
        return jsonResponse({ ok: true, message: "管理员密码已更新" });
      } catch (e) {
        return jsonResponse({ error: "密码更新失败，请稍后重试" }, 500);
      }
    }

    // ========== 用长期会话（Cookie / 兼容请求头）换取 60 秒动作令牌（自动续期用） ==========
    if (path === "/auth/action-token" && req.method === "POST") {
      const s = await requireSessionHeader();
      if (s.error) return jsonResponse({ error: s.error, code: s.code || "SESSION_INVALID" }, 401);
      const country = s.role === "admin" ? "" : await resolveCountryCode(req).catch(function () { return "UNKNOWN"; });
      const deny = await evaluateAccess(s.username, s.role, country, {});
      if (deny) {
        logAudit("ACTION_TOKEN_DENIED", s.username, "users", s.username, deny.code + " " + (deny.error || ""), "/auth/action-token", "", "blocked");
        return jsonResponse({ error: deny.error, code: deny.code }, deny.status);
      }
      const issued = await issueActionToken({ username: s.username, role: s.role, sessionToken: s.token });
      return jsonResponse({ ok: true, token: issued.token, userHash: issued.userHash, expiresIn: issued.expiresIn, expiresAt: issued.expiresAt });
    }

    // ========== 会话校验（供前端启动确认 / 游戏引擎 / 社区代理调用） ==========
    if (path === "/session/validate" && req.method === "GET") {
      const sess = await requireSessionHeader();
      if (sess.error) return jsonResponse({ error: sess.error }, 401);
      const country = sess.role === "admin" ? "" : await resolveCountryCode(req).catch(function () { return "UNKNOWN"; });
      const deny = await evaluateAccess(sess.username, sess.role, country, { skipMaintenance: true });
      if (deny) return jsonResponse({ error: deny.error, code: deny.code }, deny.status);
      return jsonResponse({ ok: true, username: sess.username, role: sess.role });
    }

    // ========== 邮箱状态检查（仅本人或管理员，防止匿名探测账号邮箱） ==========
    if (path === "/session/email-check" && (req.method === "POST" || req.method === "GET")) {
      let chkSess;
      let username;
      if (req.method === "POST") {
        const bad = verifyActionName("session:email-check");
        if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
        chkSess = _verifiedAction.sess;
        const body = await bodyJson();
        username = body && body.username;
      } else {
        chkSess = await requireSessionHeader();
        username = new URL(req.url).searchParams.get("username");
      }
      if (chkSess.error) return jsonResponse({ error: chkSess.error }, 401);
      if (!username) return jsonResponse({ error: "缺少 username 参数" }, 400);
      if (chkSess.role !== "admin" && String(chkSess.username) !== String(username)) {
        return jsonResponse({ error: "无权查询他人邮箱" }, 403);
      }
      const eq = await execTurso("SELECT email FROM users WHERE id=? AND email IS NOT NULL AND email != '' LIMIT 1", [username]);
      const erows = eq.data?.results?.[0]?.response?.result?.rows || eq.data?.results?.[0]?.response?.results?.rows || [];
      // 只回答“有没有绑”，不回传邮箱明文（减少前端 XSS 命中后的二次泄密面）
      return jsonResponse({ hasEmail: erows.length > 0 });
    }

    // ========== 会话校验：HttpOnly Cookie 优先，兼容旧请求头令牌 ==========
    // 长期会话校验：只用于内部 /session/validate、/auth/action-token 与 GET 兼容接口
    async function requireSessionHeader() {
      const kindHeader = String(req.headers.get("x-session-kind") || "").toLowerCase();
      const headerToken = (req.headers.get("x-session-token") || "").trim();
      let token = headerToken;
      let fromCookie = false;
      if (!token) {
        const cookies = requestCookies();
        if (kindHeader === "admin") token = cookies["__Host-jit_admin_sid"] || cookies["jit_admin_sid"] || "";
        else token = cookies["__Host-jit_sid"] || cookies["jit_sid"] || "";
        fromCookie = !!token;
      }
      if (!token) return { error: "缺少登录会话，请先登录", code: "SESSION_INVALID" };
      // 1) 标准会话
      const q = await execTurso("SELECT username, role, expires_at FROM sessions WHERE token=?", [token]);
      const rows = q.data?.results?.[0]?.response?.result?.rows || q.data?.results?.[0]?.response?.results?.rows || [];
      if (rows.length > 0) {
        const username = rows[0][0]?.value ?? rows[0][0];
        const role = rows[0][1]?.value ?? rows[0][1];
        const exp = rows[0][2]?.value ?? rows[0][2];
        if (exp && new Date(exp).getTime() < Date.now()) return { error: "会话已过期，请重新登录", code: "SESSION_INVALID" };
        if (kindHeader === "admin" && String(role || "user") !== "admin") {
          return { error: "需要管理员会话", code: "SESSION_INVALID" };
        }
        return { username: String(username), role: String(role || "user"), token, fromCookie: fromCookie };
      }
      if (fromCookie) return { error: "会话无效，请重新登录", code: "SESSION_INVALID" };
      // 2) 兼容 OAuth token（仅旧请求头令牌；Cookie 必须是 sessions 表中的正式会话）
      const q2 = await execTurso("SELECT username, expires_at FROM oauth_tokens WHERE token=? LIMIT 1", [token]);
      const rows2 = q2.data?.results?.[0]?.response?.result?.rows || q2.data?.results?.[0]?.response?.results?.rows || [];
      if (rows2.length > 0) {
        const username = rows2[0][0]?.value ?? rows2[0][0];
        const expMs = Number(rows2[0][1]?.value ?? rows2[0][1] ?? 0);
        if (expMs > 0 && Date.now() >= expMs) return { error: "OAuth 会话已过期，请重新登录", code: "SESSION_INVALID" };
        if (kindHeader === "admin") return { error: "需要管理员会话", code: "SESSION_INVALID" };
        return { username: String(username), role: "user", token, fromCookie: false };
      }
      return { error: "会话无效，请重新登录", code: "SESSION_INVALID" };
    }

    // 业务接口统一要求：有效的 60 秒动作令牌 + 请求签名（verifier 已在入口处完成）
    async function requireSession() {
      if (_verifiedAction && _verifiedAction.sess) return _verifiedAction.sess;
      return { error: "缺少动作令牌与请求签名，请重新登录", code: "ACTION_REQUIRED" };
    }

    // ========== 资金操作限流（60 秒内同操作人最多 15 次） ==========
    async function rateLimitPoints(operator) {
      try {
        const q = await execTurso(
          "SELECT COUNT(*) AS c FROM audit_logs WHERE action='POINTS_CHANGE' AND operator=? AND created_at > ?",
          [operator, new Date(Date.now() - 60000).toISOString()]);
        const rows = q.data?.results?.[0]?.response?.result?.rows || q.data?.results?.[0]?.response?.results?.rows || [];
        const c = rows.length > 0 ? Number(rows[0][0]?.value ?? rows[0][0] ?? 0) : 0;
        if (c >= 15) {
          logAudit("RATE_LIMIT", operator, "", "", "60 秒内积分操作超频被限流", "/points", "", "blocked");
          return true;
        }
      } catch (e) {}
      return false;
    }

    // ========== 积分操作（业务动作映射） ==========
    // 前端只传业务动作名称，积分多少、规则全部由中转层决定，杜绝前端篡改
    // ========== 抽奖开奖（服务端唯一可信源） ==========
    // 折扣、最终价、积分全部由服务端抽取并落库；客户端只负责播放动画。
    if (path === "/lottery/draw" && req.method === "POST") {
      const _badDrawAct = verifyActionName("lottery:draw");
      if (_badDrawAct) return jsonResponse({ error: _badDrawAct.error, code: _badDrawAct.code }, 401);
      const body = await bodyJson();
      const { userId, voucherId, poolType } = body || {};

      const drawSess = await requireSession();
      if (drawSess.error) return jsonResponse({ error: "未登录或会话已失效，请重新登录" }, 401);
      if (drawSess.username !== userId && drawSess.role !== "admin") {
        return jsonResponse({ error: "无权执行该操作" }, 403);
      }
      if (!voucherId) return jsonResponse({ error: "缺少凭证ID" }, 400);

      try { await execTurso("CREATE TABLE IF NOT EXISTS lottery_draws (id TEXT PRIMARY KEY, user_id TEXT, voucher_id TEXT UNIQUE, discount TEXT, value TEXT, points INTEGER, created_at TEXT)", []); } catch (e) {}

      const vq = await execTurso("SELECT user_id, amount, discount, status FROM vouchers WHERE id=?", [String(voucherId)]);
      const vr = vq.data.results?.[0]?.response?.result || vq.data.results?.[0]?.response?.results || vq.data.results?.[0];
      const vrows = (vr && vr.rows) ? vr.rows : [];
      if (vrows.length === 0) return jsonResponse({ error: "凭证不存在" }, 404);
      const vOwner = vrows[0][0]?.value ?? vrows[0][0];
      if (String(vOwner) !== String(userId) && drawSess.role !== "admin") {
        return jsonResponse({ error: "无权操作该凭证" }, 403);
      }
      const vStatus = String(vrows[0][3]?.value ?? vrows[0][3] ?? "");
      if (drawSess.role !== "admin" && ["待审核", "pending", ""].indexOf(vStatus) === -1) {
        return jsonResponse({ error: "凭证已进入审核/交易流程，不能再抽奖" }, 400);
      }

      // 每日开奖次数上限（按中国时区 0 点统计），防止脚本批量建券刷抽奖
      const cnNow = Date.now();
      const dayStart = new Date(cnNow - ((cnNow + 8 * 3600 * 1000) % (24 * 3600 * 1000))).toISOString();
      const drawCnt = await dbCount("SELECT COUNT(*) AS cnt FROM lottery_draws WHERE user_id=? AND created_at>=?", [userId, dayStart]);
      if (drawSess.role !== "admin" && drawCnt >= 20) {
        return jsonResponse({ error: "今日开奖次数已达上限，请明天再试" }, 429);
      }

      const dq = await execTurso("SELECT discount FROM lottery_draws WHERE voucher_id=?", [String(voucherId)]);
      const dr = dq.data.results?.[0]?.response?.result || dq.data.results?.[0]?.response?.results || dq.data.results?.[0];
      if (dr && dr.rows && dr.rows.length > 0) {
        return jsonResponse({ error: "该凭证已抽过奖，不能重复抽取" }, 400);
      }

      // 与服务端奖池一致：7折~14折
      const SCRATCH_POOL = [
        { discount: "7折",   value: 0.7,  weight: 5 },
        { discount: "8折",   value: 0.8,  weight: 5 },
        { discount: "9折",   value: 0.9,  weight: 10 },
        { discount: "9.5折", value: 0.95, weight: 15 },
        { discount: "10折",  value: 1.0,  weight: 25 },
        { discount: "11折",  value: 1.1,  weight: 15 },
        { discount: "12折",  value: 1.2,  weight: 10 },
        { discount: "13折",  value: 1.3,  weight: 10 },
        { discount: "14折",  value: 1.4,  weight: 5 }
      ];
      const totalWeight = SCRATCH_POOL.reduce(function(s, x) { return s + x.weight; }, 0);
      const rbuf = new Uint32Array(1);
      crypto.getRandomValues(rbuf);
      let roll = rbuf[0] % totalWeight;
      let picked = SCRATCH_POOL[SCRATCH_POOL.length - 1];
      for (let i = 0; i < SCRATCH_POOL.length; i++) {
        if (roll < SCRATCH_POOL[i].weight) { picked = SCRATCH_POOL[i]; break; }
        roll -= SCRATCH_POOL[i].weight;
      }

      const amountNum = parseFloat(vrows[0][1]?.value ?? vrows[0][1] ?? 0) || 0;
      const finalPrice = (amountNum * picked.value).toFixed(2) + "元";
      const pointsAward = picked.value <= 0.95 ? 50 : 60;
      const now = new Date().toISOString();
      const drawId = "ldraw_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
      const bizNo = "lottery_" + String(voucherId);
      const mkArg = (v) => ({ type: "text", value: String(v) });
      // 安全：开奖只记录「应发积分」，不入账。积分必须在管理员审核通过后，
      // 由 vouchers.update_status 以 voucher_review_<凭证ID> 幂等入账，
      // 杜绝脚本重复开奖/建券凭空增发积分。
      const monthKey = new Date().toISOString().substring(0, 7);
      const umrId = "umr_" + userId + "_" + monthKey;
      const requests = [
        { type: "execute", stmt: { sql: "INSERT OR IGNORE INTO lottery_draws (id,user_id,voucher_id,discount,value,points,created_at) VALUES (?,?,?,?,?,?,?)", args: [drawId, userId, String(voucherId), picked.discount, String(picked.value), pointsAward, now].map(mkArg) } },
        { type: "execute", stmt: { sql: "UPDATE vouchers SET discount=?, final_price=?, updated_at=? WHERE id=?", args: [picked.discount, finalPrice, now, String(voucherId)].map(mkArg) } },
        { type: "execute", stmt: { sql: "SELECT COALESCE(points,0) FROM users WHERE id=?", args: [userId].map(mkArg) } },
        // 抽奖记录由服务端直接落库，前端不能伪造中奖结果
        { type: "execute", stmt: { sql: "INSERT OR IGNORE INTO lottery_records (id, user_id, voucher_id, pool_type, prize_id, prize_name, prize_cash, prize_rate, voucher_amount, final_reward, is_win, created_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)", args: ["lr_" + String(voucherId), userId, String(voucherId), String(poolType || "scratch"), "", picked.discount, 0, String(picked.value), String(amountNum || 0), 0, 1, now].map(mkArg) } },
        // 月度奖励统计同样由服务端维护
        { type: "execute", stmt: { sql: "INSERT INTO user_monthly_rewards (id,user_id,month_key,total_reward,draw_count,updated_at) VALUES (?,?,?,?,1,?) ON CONFLICT(id) DO UPDATE SET total_reward = total_reward + ?, draw_count = draw_count + 1, updated_at=?", args: [umrId, userId, monthKey, pointsAward, now, pointsAward, now].map(mkArg) } }
      ];
      const lres = await fetch(TURSO_API, { method: "POST", headers: { Authorization: "Bearer " + TURSO_TOKEN, "Content-Type": "application/json" }, body: JSON.stringify({ requests }) });
      const ldata = await lres.json().catch(function() { return {}; });
      if (!lres.ok) throw new Error("开奖落库失败");
      let balance = null;
      try {
        const br = (ldata.results || [])[2]?.response?.result || (ldata.results || [])[2]?.response?.results || (ldata.results || [])[2];
        if (br && br.rows) balance = br.rows[0]?.[0]?.value ?? br.rows[0]?.[0];
      } catch (e) {}
      logAudit("LOTTERY_DRAW", userId, "vouchers", String(voucherId), "服务端开奖 " + picked.discount + "，待审核发放 " + pointsAward + " 积分", "/lottery/draw", bizNo, "ok");
      return jsonResponse({
        ok: true,
        discount: picked.discount,
        value: picked.value,
        finalPrice: finalPrice,
        points: 0,
        pointsPending: true,
        pendingPoints: pointsAward,
        balance: balance,
        poolType: String(poolType || "scratch")
      });
    }

    // ========== 积分业务动作（规则由服务端决定） ==========
    if (path === "/points/action" && req.method === "POST") {
      const body = await bodyJson();
      const { action, userId, params } = body;
      if (!action || !userId) return jsonResponse({ error: "缺少 action 或 userId" }, 400);
      const _badPtAct = verifyActionName("points:action:" + String(action));
      if (_badPtAct) return jsonResponse({ error: _badPtAct.error, code: _badPtAct.code }, 401);

      // 鉴权：所有积分动作必须登录，且只能作用于本人（管理员可代操作）
      const actSess = await requireSession();
      if (actSess.error) {
        return jsonResponse({ error: "未登录或会话已失效，请重新登录" }, 401);
      }
      if (actSess.username !== userId && actSess.role !== "admin") {
        logAudit("POINTS_ACTION_FORBIDDEN", actSess.username, "users", String(userId), "越权执行积分动作: " + String(action), "/points/action", "", "blocked");
        return jsonResponse({ error: "无权执行该操作" }, 403);
      }

      const p = params || {};

      // ======== 服务端可信随机与统计（客户端不得参与金额计算） ========
      const _cryptoRand = function(n) {
        const buf = new Uint32Array(1);
        crypto.getRandomValues(buf);
        return buf[0] % n;
      };
      const _rowsOf = function(q) {
        const r = q && q.data && q.data.results && q.data.results[0]
          ? (q.data.results[0].response?.result || q.data.results[0].response?.results || q.data.results[0])
          : null;
        return (r && r.rows) ? r.rows : [];
      };
      const _cell = function(row, i) {
        if (!row) return undefined;
        return row[i] && typeof row[i] === "object" ? (row[i].value ?? row[i]) : row[i];
      };
      // 中国时区当天 0 点
      const _dayStartIso = function() {
        const nowMs = Date.now();
        const cnMidnight = nowMs - ((nowMs + 8 * 3600 * 1000) % (24 * 3600 * 1000));
        return new Date(cnMidnight).toISOString();
      };
      const _ledgerCountToday = async function(uid, act) {
        const q = await execTurso(
          "SELECT COUNT(*) FROM ledger WHERE user_id=? AND biz_no LIKE ? AND created_at>=?",
          [uid, "biz_" + uid + "_" + act + "_%", _dayStartIso()]
        );
        const rows = _rowsOf(q);
        return rows.length ? Number(_cell(rows[0], 0) || 0) : 0;
      };
      const _pointsOf = async function(uid) {
        const q = await execTurso("SELECT COALESCE(points,0) FROM users WHERE id=?", [uid]);
        const rows = _rowsOf(q);
        return rows.length ? Number(_cell(rows[0], 0) || 0) : 0;
      };
      // ======== 领取奖励前的服务端事实校验（防前端直接刷任务分） ========
      const _cnToday = function() {
        return new Date(Date.now() + 8 * 3600 * 1000).toISOString().slice(0, 10);
      };
      const _countToday = async function(table, uid, extraWhere) {
        const q = await execTurso(
          "SELECT COUNT(*) FROM " + table + " WHERE user_id=? AND created_at>=?" + (extraWhere || ""),
          [uid, _dayStartIso()]
        );
        const rows = _rowsOf(q);
        return rows.length ? Number(_cell(rows[0], 0) || 0) : 0;
      };
      const _vouchersToday = async function(uid) { return _countToday("vouchers", uid); };
      const _drawsToday = async function(uid) { return _countToday("lottery_draws", uid); };
      const _signedInToday = async function(uid) {
        const q = await execTurso("SELECT sign_ins, last_sign_in FROM users WHERE id=?", [uid]);
        const rows = _rowsOf(q);
        if (!rows.length) return false;
        let signIns = [];
        try { signIns = JSON.parse(String(_cell(rows[0], 0) || "[]")); } catch (e) {}
        if (!Array.isArray(signIns)) signIns = [];
        return signIns.indexOf(_cnToday()) > -1 || String(_cell(rows[0], 1) || "") === _cnToday();
      };
      const _streakDays = async function(uid) {
        const q = await execTurso("SELECT streak_days FROM users WHERE id=?", [uid]);
        const rows = _rowsOf(q);
        return rows.length ? Number(_cell(rows[0], 0) || 0) : 0;
      };
      const _monthSpend = async function(uid) {
        const cn = new Date(Date.now() + 8 * 3600 * 1000);
        const monthStart = Date.UTC(cn.getUTCFullYear(), cn.getUTCMonth(), 1) - 8 * 3600 * 1000;
        const q = await execTurso(
          "SELECT COALESCE(SUM(CAST(amount AS REAL)),0) FROM vouchers WHERE user_id=? AND created_at>=?",
          [uid, new Date(monthStart).toISOString()]
        );
        const rows = _rowsOf(q);
        return rows.length ? Number(_cell(rows[0], 0) || 0) : 0;
      };
      // 冻结账户禁止赚取/消耗积分（服务端强制执行，不能只依赖前端）
      if (actSess.role !== "admin") {
        const fq = await execTurso("SELECT COALESCE(frozen,0) FROM users WHERE id=? LIMIT 1", [userId]);
        const frows = _rowsOf(fq);
        if (frows.length && Number(_cell(frows[0], 0) || 0) === 1) {
          logAudit("POINTS_ACTION_FROZEN", userId, "users", String(userId), "冻结账户尝试执行动作: " + String(action), "/points/action", "", "blocked");
          return jsonResponse({ error: "积分账户已冻结，暂不可赚取或消耗积分" }, 403);
        }
      }
      // 必须与 js/wheel.js 的 SEGMENTS 顺序完全一致
      const WHEEL_SEGMENTS = [
        { label: "+10", delta: 10 },
        { label: "-10", delta: -10 },
        { label: "+20", delta: 20 },
        { label: "-20", delta: -20 },
        { label: "+30", delta: 30 },
        { label: "+40", delta: 40 },
        { label: "+50", delta: 50 }
      ];

      // ======== 积分规则表（唯一可信源） ========
      const R = {
        // 每日任务（服务端限次 + 服务端校验完成事实）
        daily_task_add_voucher:      { delta: 15,  reason: "完成每日「添加凭证」任务", dailyLimit: 1, verify: async (uid) => (await _vouchersToday(uid)) >= 1 },
        daily_task_3_draws:          { delta: 30,  reason: "完成每日「完成3次抽奖」任务", dailyLimit: 1, verify: async (uid) => (await _drawsToday(uid)) >= 3 },
        // 连续打卡
        checkin_streak:              { delta: 10,  reason: () => "连续打卡" + (p.streak || 0) + "天奖励", dailyLimit: 1, verify: async (uid) => await _signedInToday(uid) },
        // 消费达人
        spending_master:             { delta: 100, reason: "完成「消费达人」任务（月消费≥¥5000）", dailyLimit: 1, verify: async (uid) => (await _monthSpend(uid)) >= 5000 },
        // 添加凭证（每张凭证当天只能兑换一次奖励）
        add_voucher:                 { delta: 15,  reason: "添加凭证", dailyLimit: 20, verify: async (uid, act) => (await _vouchersToday(uid)) > (await _ledgerCountToday(uid, act)) },
        add_online_voucher:          { delta: 15,  reason: "添加线上购物凭证", dailyLimit: 20, verify: async (uid, act) => (await _vouchersToday(uid)) > (await _ledgerCountToday(uid, act)) },
        add_appliance_voucher:       { delta: 15,  reason: "添加电器补贴凭证", dailyLimit: 20, verify: async (uid, act) => (await _vouchersToday(uid)) > (await _ledgerCountToday(uid, act)) },
        // 凭证审核（只能由管理员触发，否则任何用户可反复给自己加 25 分）
        voucher_approved:            { delta: 25,  reason: "凭证审核通过", requireAdmin: true },
        // 连续N天添加凭证（服务端校验：今天已签到且连续天数为3的倍数）
        streak_bonus:                { delta: 30,  reason: () => "连续" + (p.streak || 0) + "天添加凭证奖励", dailyLimit: 1, verify: async (uid) => (await _signedInToday(uid)) && ((await _streakDays(uid)) % 3 === 0) },
        // 积分抵消（只会扣分，且扣分前有余额护栏）
        points_offset: {
          calc: function() {
            const yuan = Number(p.amountYuan || 0);
            if (!yuan || yuan <= 0) return null;
            const needed = Math.ceil(yuan * 10);
            if (needed > 100000) return null;
            return { delta: -needed, reason: "积分抵消¥" + yuan.toFixed(2) };
          }
        },
        points_offset_payment: {
          calc: function() {
            const pts = Number(p.maxPoints || 0);
            if (!pts || pts <= 0) return null;
            return { delta: -pts, reason: "用积分抵消 ¥" + (pts / 10).toFixed(2) + " 支付差额" };
          }
        },
        // 幸运抽奖兑换
        lucky_lottery_exchange:      { delta: -45, reason: "兑换幸运抽奖1次" },
        // 转盘：结果由服务端抽取，客户端传什么金额都不生效
        wheel_free_reward: {
          dailyLimit: 1,
          calc: async function() {
            const idx = _cryptoRand(WHEEL_SEGMENTS.length);
            const seg = WHEEL_SEGMENTS[idx];
            const delta = seg.delta > 0 ? seg.delta : 0; // 免费抽不扣分
            return { delta: delta, reason: "转盘免费抽奖 " + seg.label, extra: { prizeIndex: idx, prizeLabel: seg.label } };
          }
        },
        wheel_reward: {
          calc: async function() {
            const cost = 10;
            const bal = await _pointsOf(userId);
            if (bal < cost) return { error: "积分不足，转盘需要 " + cost + " 积分" };
            const idx = _cryptoRand(WHEEL_SEGMENTS.length);
            const seg = WHEEL_SEGMENTS[idx];
            return {
              delta: seg.delta - cost,
              reason: "转盘抽奖 " + seg.label + "（消耗" + cost + "积分）",
              extra: { prizeIndex: idx, prizeLabel: seg.label, cost: cost }
            };
          }
        },
        // 抽奖折扣/完整奖励：改由 /lottery/draw 服务端开奖并结算，这里一律拒绝
        lottery_discount_reward: {
          calc: function() { return { error: "抽奖已改为服务端开奖，请刷新页面后重试" }; }
        },
        lottery_full_reward: {
          calc: function() { return { error: "抽奖已改为服务端开奖，请刷新页面后重试" }; }
        },
        // 装扮：只能是扣分，且服务端限制上限
        unlock_outfit: {
          calc: function() {
            const cost = Number(p.cost || 0);
            if (!cost || cost <= 0 || cost > 1000) return null;
            return { delta: -cost, reason: "解锁装扮: " + String(p.outfitId || "unknown").slice(0, 30) };
          }
        },
        // 邀请好友（前端未使用，仅管理员可补发）
        invite_reward:               { delta: 50,  reason: "邀请好友奖励", requireAdmin: true },
        // 管理员调整（必须管理员会话）
        admin_adjust: {
          requireAdmin: true,
          calc: function() {
            const d = Number(p.delta || 0);
            if (!d || Math.abs(d) > 1000000) return null;
            return { delta: d, reason: String(p.reason || "管理员调整积分").slice(0, 200) };
          }
        },
      };

      const rule = R[action];
      if (!rule) return jsonResponse({ error: "未知的业务动作: " + action }, 400);

      // 管理员动作必须验证会话
      if (rule.requireAdmin) {
        const sess = await requireSession();
        if (sess.error || sess.role !== "admin") {
          logAudit("POINTS_ACTION_UNAUTHORIZED", String(sess.username || "anonymous"), "users", String(userId), "非管理员尝试执行管理动作: " + action, "/points/action", "", "blocked");
          return jsonResponse({ error: "无权操作" }, 403);
        }
      }

      // 完成事实校验：任务奖励必须有对应的服务端数据支撑
      if (typeof rule.verify === "function") {
        let passed = false;
        try { passed = await rule.verify(userId, action); } catch (e) { passed = false; }
        if (!passed) {
          logAudit("POINTS_ACTION_REJECTED", String(actSess.username || ""), "users", String(userId), "任务条件未满足: " + action, "/points/action", "", "blocked");
          return jsonResponse({ error: "任务条件未满足，暂时无法领取该奖励" }, 400);
        }
      }

      // 每日限次（按 ledger 流水统计，不信任前端）
      if (rule.dailyLimit) {
        const usedToday = await _ledgerCountToday(userId, action);
        if (usedToday >= rule.dailyLimit) {
          return jsonResponse({ error: "今日该操作次数已用完" }, 429);
        }
      }

      // 计算 delta 和 reason（calc 允许异步，金额由服务端决定）
      let result;
      if (typeof rule.calc === "function") {
        result = await rule.calc();
        if (!result) return jsonResponse({ error: "参数无效" }, 400);
        if (result.error) return jsonResponse({ error: result.error }, 400);
      } else {
        const reason = typeof rule.reason === "function" ? rule.reason() : rule.reason;
        result = { delta: rule.delta, reason: reason };
      }
      if (!result || Math.abs(result.delta) > 100000000) return jsonResponse({ error: "变动金额超限" }, 400);

      // 余额护栏：扣分前必须确认余额充足，禁止负余额/超支（不能只靠 MAX(0) 静默兜底）
      if (result.delta < 0 && actSess.role !== "admin") {
        const balNow = await _pointsOf(userId);
        if (balNow + result.delta < 0) {
          logAudit("POINTS_ACTION_INSUFFICIENT", String(actSess.username || ""), "users", String(userId), "余额不足被拒绝: " + action + "（余额 " + balNow + "，需 " + (-result.delta) + "）", "/points/action", "", "blocked");
          return jsonResponse({ error: "积分余额不足（当前 " + balNow + " 积分）", balance: balNow }, 400);
        }
      }

      // 积分抵消支付：同一凭证只允许抵消一次（幂等单号绑定凭证，防重放重复扣分/重复入账）
      let fixedBizNo = "";
      if (action === "points_offset_payment" && p.voucherId) {
        const vOwner = await dbVoucherOwner(p.voucherId);
        if (String(vOwner) !== String(userId)) {
          return jsonResponse({ error: "无权操作该凭证" }, 403);
        }
        fixedBizNo = "points_offset_" + String(p.voucherId);
        const dupCnt = await dbCount("SELECT COUNT(*) AS cnt FROM ledger WHERE biz_no=?", [fixedBizNo]);
        if (dupCnt > 0) return jsonResponse({ error: "该订单已使用积分抵消，请勿重复提交", duplicate: true, balance: await _pointsOf(userId) }, 409);
      }

      // 复用积分账务逻辑（幂等入账）
      const bizNo = fixedBizNo || ("biz_" + userId + "_" + action + "_" + Date.now().toString(36) + "_" + Math.random().toString(36).slice(2, 5));
      const now = new Date().toISOString();
      const lid = "ld_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
      const mkArg = (v) => ({ type: "text", value: String(v) });
      // 借记护栏（第二道）：上面是 JS 预检，并发下仍可能同时通过；
      // 这里把“流水余额 >= 扣减额”写进同一条 INSERT 的 WHERE，
      // 让数据库单语句原子地拒绝超额扣减，不依赖 MAX(0) 静默兜底。
      const debitGuard = result.delta < 0
        ? " AND (SELECT COALESCE(SUM(amount),0) FROM ledger WHERE user_id=?)+? >= 0"
        : "";
      const ledgerSql = "INSERT INTO ledger (id, biz_no, user_id, amount, balance_after, reason, ref_id, operator, created_at) SELECT ?,?,?,?,(SELECT COALESCE(points,0) FROM users WHERE id=?)+?,?,?,?,? WHERE NOT EXISTS (SELECT 1 FROM ledger WHERE biz_no=?)" + debitGuard;
      const ledgerArgs = [lid, bizNo, userId, result.delta, userId, result.delta, result.reason, action, "engine", now, bizNo].map(mkArg);
      if (result.delta < 0) { ledgerArgs.push(mkArg(userId)); ledgerArgs.push(mkArg(result.delta)); }
      const requests = [
        { type: "execute", stmt: { sql: ledgerSql, args: ledgerArgs } },
        { type: "execute", stmt: { sql: "UPDATE users SET points=MAX(0,(SELECT COALESCE(SUM(amount),0) FROM ledger WHERE user_id=?)), updated_at=? WHERE id=? AND EXISTS (SELECT 1 FROM ledger WHERE biz_no=?)", args: [userId, now, userId, bizNo].map(mkArg) } },
        { type: "execute", stmt: { sql: "SELECT COALESCE(points,0) AS p FROM users WHERE id=?", args: [userId].map(mkArg) } },
        // 展示用积分流水由服务端同步写入（按 biz_no 幂等），前端不得自行插入
        { type: "execute", stmt: { sql: "INSERT OR IGNORE INTO points_records (id,user_id,delta,reason,created_at) SELECT ?,?,?,?,? WHERE EXISTS (SELECT 1 FROM ledger WHERE biz_no=?)", args: ["plog_" + bizNo, userId, result.delta, result.reason, now, bizNo].map(mkArg) } }
      ];
      const tres = await fetch(TURSO_API, { method:"POST", headers:{ Authorization:"Bearer "+TURSO_TOKEN, "Content-Type":"application/json" }, body:JSON.stringify({ requests }) });
      const td = await tres.json();
      if (!tres.ok) throw new Error("账务执行失败: " + JSON.stringify(td).substring(0,300));
      const first = (td.results||[])[0]?.response?.result || (td.results||[])[0]?.response?.results || (td.results||[])[0];
      const inserted = (first ? (first.rows_affected ?? first.row_count ?? first.rows_written ?? 0) : 0) > 0;
      if (!inserted && result.delta < 0) {
        logAudit("POINTS_INSUFFICIENT_ATOMIC", String(actSess.username || ""), "users", userId, "并发下余额不足，原子护栏拒绝扣减: " + action, "/points/action", "", "blocked");
        return jsonResponse({ error: "积分余额不足，操作未执行" }, 400);
      }
      let balance = null;
      try { const br = (td.results||[])[2]?.response?.result || (td.results||[])[2]?.response?.results || (td.results||[])[2]; if (br&&br.rows) balance = br.rows[0]?.[0]?.value ?? br.rows[0]?.[0]; } catch(e){}
      logAudit("POINTS_ACTION", "engine", "users", userId, action + " → " + (result.delta>0?"+":"")+result.delta+" 积分", "/points/action", bizNo, inserted?"ok":"dup");
      return jsonResponse(Object.assign({ ok: true, inserted, balance, bizNo, delta: result.delta, reason: result.reason }, result.extra || {}));
    }

    // ========== 积分操作（直接入账，兼容旧版） ==========
    // 所有余额变动必须走这里：先落 ledger 流水（biz_no 幂等），再更新 users.points。
    // 同一 bizNo 重复提交只生效一次，防止重复扣款/加款。
    if (path === "/points" && req.method === "POST") {
      const _badPointsAct = verifyActionName("points:direct");
      if (_badPointsAct) return jsonResponse({ error: _badPointsAct.error, code: _badPointsAct.code }, 401);
      const body = await bodyJson();
      const { bizNo, userId, delta, reason, refId, operator } = body;

      // 会话校验：必须登录；普通用户只能操作自己的积分
      const sess = await requireSession();
      if (sess.error) {
        logAudit("POINTS_NO_SESSION", String(operator || "anonymous"), "users", String(userId || ""), sess.error, "/points", String(bizNo || ""), "blocked");
        return jsonResponse({ error: "未登录或会话已失效，请重新登录" }, 401);
      }
      const isAdminSession = sess.role === "admin";
      // 该端点允许直接指定金额，仅服务端/管理员可用；普通用户只能走 /points/action 业务动作
      if (!isAdminSession) {
        logAudit("POINTS_FORBIDDEN", sess.username, "users", String(userId || ""), "普通用户禁止直接调用 /points", "/points", String(bizNo || ""), "blocked");
        return jsonResponse({ error: "无权直接操作积分，请使用业务动作接口" }, 403);
      }
      const sessionOperator = "admin";
      if (await rateLimitPoints(sessionOperator)) {
        return jsonResponse({ error: "操作过于频繁，请稍后再试" }, 429);
      }

      if (!bizNo || typeof bizNo !== "string" || bizNo.length > 64) {
        return jsonResponse({ error: "缺少合法幂等单号 bizNo" }, 400);
      }
      if (!userId || typeof userId !== "string" || userId.length > 50) {
        return jsonResponse({ error: "缺少合法 userId" }, 400);
      }
      const why = String(reason || "").slice(0, 200);
      const amt = Math.round(Number(delta || 0));
      // 免费转盘抽到负数扇区时按 0 结算，但仍然要留一条流水用于每日次数统计
      const zeroAllowed = amt === 0 && why.indexOf("免费抽奖") !== -1;
      if ((!amt || !isFinite(amt)) && !zeroAllowed) return jsonResponse({ error: "变动金额必须为非零数字" }, 400);
      if (Math.abs(amt) > 100000000) return jsonResponse({ error: "单笔变动金额超限" }, 400);
      const ref = String(refId || "").slice(0, 100);
      const op = String(sessionOperator || operator || "system").slice(0, 50);
      const now = new Date().toISOString();
      const lid = "ld_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);

      // 原子 pipeline（Turso 在同一事务执行全部语句）：
      // 1) 幂等插入流水（biz_no 唯一，已存在则跳过）
      // 2) 余额 = 该用户流水 SUM（原则：流水唯一可信源，余额为派生视图；重放时流水不增→余额不变）
      // 3) 读取最新余额返回
      const mkArg = (v) => ({ type: "text", value: String(v) });
      const requests = [
        {
          type: "execute",
          stmt: {
            sql: "INSERT INTO ledger (id, biz_no, user_id, amount, balance_after, reason, ref_id, operator, created_at) SELECT ?, ?, ?, ?, (SELECT COALESCE(points,0) FROM users WHERE id=?) + ?, ?, ?, ?, ? WHERE NOT EXISTS (SELECT 1 FROM ledger WHERE biz_no=?)",
            args: [lid, bizNo, userId, amt, userId, amt, why, ref, op, now, bizNo].map(mkArg)
          }
        },
        {
          type: "execute",
          stmt: {
            sql: "UPDATE users SET points = MAX(0,(SELECT COALESCE(SUM(amount),0) FROM ledger WHERE user_id=?)), updated_at=? WHERE id=? AND EXISTS (SELECT 1 FROM ledger WHERE biz_no=?)",
            args: [userId, now, userId, bizNo].map(mkArg)
          }
        },
        {
          type: "execute",
          stmt: {
            sql: "SELECT COALESCE(points,0) AS p FROM users WHERE id=?",
            args: [userId].map(mkArg)
          }
        }
      ];

      const tursoRes = await fetch(TURSO_API, {
        method: "POST",
        headers: { Authorization: `Bearer ${TURSO_TOKEN}`, "Content-Type": "application/json" },
        body: JSON.stringify({ requests }),
      });
      const pData = await tursoRes.json();
      if (!tursoRes.ok) {
        throw new Error("账务执行失败: " + JSON.stringify(pData).substring(0, 300));
      }
      const pResults = pData.results || [];
      const first = pResults[0]?.response?.result || pResults[0]?.response?.results || pResults[0];
      const insertedRows = first ? (first.rows_affected ?? first.row_count ?? first.rows_written ?? 0) : 0;
      const inserted = insertedRows > 0;
      // 余额
      let balance = null;
      try {
        const balRes = pResults[2]?.response?.result || pResults[2]?.response?.results || pResults[2];
        if (balRes && balRes.rows) balance = balRes.rows[0]?.[0]?.value ?? balRes.rows[0]?.[0];
      } catch (e) {}
      logAudit("POINTS_CHANGE", op, "users", userId, (amt > 0 ? "+" : "") + amt + " 积分： " + why, "/points", bizNo, inserted ? "ok" : "dup");
      return jsonResponse({ ok: true, inserted, balance, bizNo });
    }

    // ========== 余额查询（只能查自己，越权拒绝并记日志） ==========
    if (path === "/balance" && req.method === "POST") {
      const _badBalAct = verifyActionName("balance:get");
      if (_badBalAct) return jsonResponse({ error: _badBalAct.error, code: _badBalAct.code }, 401);
      const body = await bodyJson();
      const { userId, viewer } = body;
      if (!userId || typeof userId !== "string" || userId.length > 50) {
        return jsonResponse({ error: "缺少合法 userId" }, 400);
      }
      // 强制会话校验
      const sess = await requireSession();
      if (sess.error) {
        logAudit("BALANCE_NO_SESSION", String(viewer || "anonymous"), "users", userId, sess.error, "/balance", "", "blocked");
        return jsonResponse({ error: sess.error }, 403);
      }
      const isAdminSession = sess.role === "admin";
      // 身份只认签名令牌，忽略前端传入的 viewer
      if (!isAdminSession && String(sess.username) !== String(userId)) {
        logAudit("BALANCE_QUERY_BLOCKED", sess.username, "users", userId, "越权查询他人余额被拒绝", "/balance", "", "blocked");
        return jsonResponse({ error: "禁止查询他人余额" }, 403);
      }
      const q = await execTurso("SELECT MAX(0,COALESCE(points,0)) AS p FROM users WHERE id=?", [userId]);
      let points = null;
      try {
        const inner = q.data.results?.[0]?.response?.result || q.data.results?.[0]?.response?.results || q.data;
        if (inner && inner.rows) points = inner.rows[0]?.[0]?.value ?? inner.rows[0]?.[0];
      } catch (e) {}
      logAudit("BALANCE_QUERY", String(sess.username || "anonymous"), "users", userId, "查询自身余额", "/balance", "", "ok");
      return etagResponse({ ok: true, points }, "balance:" + String(sess.username || "") + ":" + String(sess.role || ""));
    }

    // ========== 显式审计日志端点（仅管理员，防止匿名刷日志） ==========
    if (path === "/audit" && req.method === "POST") {
      const _badAudAct = verifyActionName("audit:write");
      if (_badAudAct) return jsonResponse({ error: _badAudAct.error, code: _badAudAct.code }, 401);
      const auditSess = await requireSession();
      if (auditSess.error) return jsonResponse({ error: "请先登录" }, 401);
      if (auditSess.role !== "admin") return jsonResponse({ error: "无权写入审计日志" }, 403);
      const body = await bodyJson();
      const { action, targetType, targetId, detail, bizNo } = body;
      if (!action || typeof action !== "string") return jsonResponse({ error: "缺少 action" }, 400);
      logAudit(String(action).slice(0, 80), String(auditSess.username || "admin"), String(targetType || "").slice(0, 60), String(targetId || "").slice(0, 60), String(detail || "").slice(0, 500), "/audit", String(bizNo || "").slice(0, 100), "ok");
      return jsonResponse({ ok: true });
    }

    // ========== 批量建表 ==========
    if (path === "/init" && req.method === "POST") {
      // 已下线：任意 SQL 批量执行接口，等同 DROP DATABASE 公网入口
      return jsonResponse({ error: "接口已下线" }, 410);
    }

    // ========== 图片上传（GitHub API） ==========
    if (path === "/upload-image" && req.method === "POST") {
      const _badUpAct = verifyActionName("upload:image");
      if (_badUpAct) return jsonResponse({ error: _badUpAct.error, code: _badUpAct.code }, 401);
      const body = await bodyJson();
      const { base64Data } = body;
      let folder = body.folder;

      if (!base64Data) {
        return jsonResponse({ error: "缺少 base64Data" }, 400);
      }
      // 只允许白名单目录，防止路径穿越写入仓库其他位置
      if (typeof folder !== "string" || !/^[A-Za-z0-9_-]{1,40}(\/[A-Za-z0-9_-]{1,40})?$/.test(folder)) {
        folder = "system";
      }
      // 限制单张图片体积（base64 约 12MB 上限）
      if (String(base64Data).length > 12 * 1024 * 1024) {
        return jsonResponse({ error: "图片过大，请压缩后再上传" }, 413);
      }
      // 鉴权：上传必须登录，否则等于把仓库当公开图床
      const upSess = await requireSession();
      if (upSess.error) {
        return jsonResponse({ error: "未登录或会话已失效，请重新登录" }, 401);
      }
      // 配额：单用户每小时最多 20 张，防止刷爆仓库配额
      if (upSess.role !== "admin" && await guardRate("upload:u:" + upSess.username, 20, 3600)) {
        return jsonResponse({ error: "上传过于频繁，请稍后再试" }, 429);
      }
      // 文件头校验：只接受真实 JPEG / PNG，拒绝“伪装成 .jpg 的 HTML/SVG”
      const head = String(base64Data).replace(/^data:image\/[a-zA-Z0-9.+-]+;base64,/, "");
      let magic = "";
      try { magic = atob(head.substring(0, 12)); } catch (e) { magic = ""; }
      const isJpeg = magic.charCodeAt(0) === 0xFF && magic.charCodeAt(1) === 0xD8;
      const isPng = magic.charCodeAt(0) === 0x89 && magic.charCodeAt(1) === 0x50 && magic.charCodeAt(2) === 0x4E && magic.charCodeAt(3) === 0x47;
      if (!isJpeg && !isPng) return jsonResponse({ error: "只允许上传 JPEG / PNG 图片" }, 415);
      const ext = isPng ? "png" : "jpg";

      const ts = Date.now();
      const rand = Math.random().toString(36).substring(2, 8);
      const fileName = `${ts}-${rand}.${ext}`;
      const filePath = folder ? `${folder}/${fileName}` : fileName;
      const repo = "yuguo-yg-bit/yuguo-jingrong-JIT-images";

      const ghRes = await fetch(`https://api.github.com/repos/${repo}/contents/${filePath}`, {
        method: "PUT",
        headers: {
          Authorization: `Bearer ${Github_TOKEN}`,
          "Content-Type": "application/json",
          "User-Agent": "ValTown-JIT",
        },
        body: JSON.stringify({
          message: `Upload image ${folder || "system"}`,
          content: base64Data,
          branch: "main",
        }),
      });

      const ghResult = await ghRes.json();
      if (!ghRes.ok) {
        return jsonResponse({ error: "GitHub 上传失败", details: ghResult }, 500);
      }

      return jsonResponse({ ok: true, url: ghResult.content.download_url, path: filePath });
    }

    // ========== GitHub OAuth 登录入口 ==========
    if (path === "/oauth/github") {
      const clientId = process.env.GITHUB_OAUTH_CLIENT_ID;
      if (!clientId) return jsonResponse({ error: "GitHub OAuth 未配置，请设置 GITHUB_OAUTH_CLIENT_ID 环境变量" }, 500);
      const state = url.searchParams.get("state") || "default";
      const returnUrl = safeReturnUrl(url.searchParams.get("return_url") || ALLOW_ORIGINS[0]);
      const publicUrl = (process.env.PUBLIC_URL || url.origin).replace(/\/+$/, "");
      const githubAuthUrl = "https://github.com/login/oauth/authorize?" +
        "client_id=" + encodeURIComponent(clientId) +
        "&redirect_uri=" + encodeURIComponent(publicUrl + "/oauth/github/callback") +
        "&scope=" + encodeURIComponent("user:email") +
        "&state=" + encodeURIComponent(state + "|" + returnUrl);
      return new Response(null, { status: 302, headers: { "Location": githubAuthUrl } });
    }

    // ========== GitHub OAuth 回调 ==========
    if (path === "/oauth/github/callback") {
      const code = url.searchParams.get("code");
      const fullState = url.searchParams.get("state") || "default|" + ALLOW_ORIGINS[0];
      const stateParts = fullState.split("|");
      const state = stateParts[0] || "default";
      const returnUrl = safeReturnUrl(stateParts.slice(1).join("|") || ALLOW_ORIGINS[0]);

      if (!code) {
        const redirectUrl = returnUrl + "/login?oauth_error=" + encodeURIComponent("授权被取消");
        return new Response(null, { status: 302, headers: { "Location": redirectUrl } });
      }

      try {
        const clientId = process.env.GITHUB_OAUTH_CLIENT_ID;
        const clientSecret = process.env.GITHUB_OAUTH_CLIENT_SECRET;

        // 1. 用 code 换取 access_token
        const tokenRes = await fetch("https://github.com/login/oauth/access_token", {
          method: "POST",
          headers: { "Content-Type": "application/json", "Accept": "application/json", "User-Agent": "ValTown-JIT" },
          body: JSON.stringify({ client_id: clientId, client_secret: clientSecret, code: code })
        });
        const tokenData = await tokenRes.json();
        const accessToken = tokenData.access_token;
        if (!accessToken) throw new Error("获取 GitHub access_token 失败: " + (tokenData.error_description || tokenData.error || JSON.stringify(tokenData)));

        // 2. 获取 GitHub 用户信息
        const userRes = await fetch("https://api.github.com/user", {
          headers: { "Authorization": "Bearer " + accessToken, "User-Agent": "ValTown-JIT" }
        });
        const githubUser = await userRes.json();
        if (!githubUser.id) throw new Error("获取 GitHub 用户信息失败: " + (githubUser.message || ""));

        // 3. 获取邮箱
        const emailRes = await fetch("https://api.github.com/user/emails", {
          headers: { "Authorization": "Bearer " + accessToken, "User-Agent": "ValTown-JIT" }
        });
        const emails = await emailRes.json();
        const primaryEmail = Array.isArray(emails)
          ? ((emails.find(function(e) { return e.primary; }) || emails[0] || {}).email || "")
          : "";

        const githubId = String(githubUser.id);
        const githubUsername = (githubUser.login || "").replace(/[^a-zA-Z0-9_\\-]/g, "").substring(0, 39);
        const githubName = githubUser.name || githubUsername || "";
        const githubAvatar = githubUser.avatar_url || "";

        if (!githubUsername) throw new Error("无法获取有效的 GitHub 用户名");

        // 4. 查找是否已有该 OAuth 用户
        const { data: lookupData } = await execTurso(
          "SELECT id, review_status FROM users WHERE oauth_provider='github' AND oauth_id=?",
          [githubId]
        );
        const lookupResult = lookupData.results?.[0];
        let existingUsername = "";
        let existingStatus = "";

        if (lookupResult && lookupResult.type !== "error") {
          const inner = lookupResult.response?.result || lookupResult.response?.results || {};
          const rows = inner.rows || [];
          if (rows.length > 0) {
            existingUsername = typeof rows[0][0] === "object" && "value" in rows[0][0] ? rows[0][0].value : rows[0][0];
            existingStatus = typeof rows[0][1] === "object" && "value" in rows[0][1] ? rows[0][1].value : rows[0][1];
          }
        }

        const now = new Date().toISOString();

        if (existingStatus === "approved") {
          // 已审核用户 → 生成 token 直接登录
          const token = crypto.randomUUID ? crypto.randomUUID() : (Date.now().toString(36) + Math.random().toString(36).substring(2, 15));
          const expiresAt = new Date(Date.now() + 15 * 60 * 1000).toISOString();
          await execTurso(
            "INSERT INTO oauth_tokens (token, username, oauth_id, provider, created_at, expires_at) VALUES (?,?,?,?,?,?)",
            [token, existingUsername, githubId, "github", now, expiresAt]
          );
          let ghCountry = "";
          try { ghCountry = await resolveCountryCode(req); } catch (e) {}
          const redirectUrl = returnUrl + "/login?oauth_token=" + encodeURIComponent(token) + "&state=" + encodeURIComponent(state) + (String(ghCountry).toUpperCase() === "CN" ? "&region=CN" : "");
          return new Response(null, { status: 302, headers: { "Location": redirectUrl } });
        } else if (existingStatus === "pending") {
          // 已有待审核记录
          const redirectUrl = returnUrl + "/login?oauth_pending=1&username=" + encodeURIComponent(existingUsername) + "&state=" + encodeURIComponent(state);
          return new Response(null, { status: 302, headers: { "Location": redirectUrl } });
        }

        // 5. 新用户 → 检查用户名是否被普通注册占用
        const { data: nameCheck } = await execTurso(
          "SELECT id FROM users WHERE id=?",
          [githubUsername]
        );
        const nameResult = nameCheck.results?.[0];
        let finalUsername = githubUsername;
        if (nameResult && nameResult.type !== "error") {
          const inner = nameResult.response?.result || nameResult.response?.results || {};
          if ((inner.rows || []).length > 0) {
            finalUsername = "gh_" + githubId.substring(0, 30);
          }
        }

        // 6. 创建注册申请
        const regId = crypto.randomUUID ? crypto.randomUUID() : (Date.now().toString(36) + Math.random().toString(36).substring(2, 15));
        await execTurso(
          "INSERT OR REPLACE INTO registrations (id, username, password_hash, full_name, birthdate, country, province, city, referrer, review_status, oauth_provider, oauth_id, oauth_email, oauth_avatar, created_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
          [regId, finalUsername, "", githubName, "", "", "", "", "", "pending", "github", githubId, primaryEmail, githubAvatar, now]
        );

        // 同时创建/更新 users 记录（pending 状态，即使已有同名用户也写入 OAuth 字段）
        await execTurso(
          "INSERT INTO users (id, password_hash, full_name, review_status, oauth_provider, oauth_id, created_at, updated_at) VALUES (?,?,?,?,?,?,?,?) ON CONFLICT(id) DO UPDATE SET oauth_provider=EXCLUDED.oauth_provider, oauth_id=EXCLUDED.oauth_id, updated_at=EXCLUDED.updated_at",
          [finalUsername, "", githubName, "pending", "github", githubId, now, now]
        );

        const redirectUrl = returnUrl + "/login?oauth_pending=1&username=" + encodeURIComponent(finalUsername) + "&state=" + encodeURIComponent(state);
        return new Response(null, { status: 302, headers: { "Location": redirectUrl } });

      } catch (e) {
        const redirectUrl = returnUrl + "/login?oauth_error=" + encodeURIComponent(e.message || "OAuth 处理失败");
        return new Response(null, { status: 302, headers: { "Location": redirectUrl } });
      }
    }

    // ========== Microsoft OAuth 登录入口 ==========
    if (path === "/oauth/microsoft") {
      const clientId = process.env.MICROSOFT_OAUTH_CLIENT_ID;
      if (!clientId) return jsonResponse({ error: "Microsoft OAuth 未配置，请设置 MICROSOFT_OAUTH_CLIENT_ID 环境变量" }, 500);
      const state = url.searchParams.get("state") || "default";
      const returnUrl = safeReturnUrl(url.searchParams.get("return_url") || ALLOW_ORIGINS[0]);
      const publicUrl = (process.env.PUBLIC_URL || url.origin).replace(/\/+$/, "");
      const msAuthUrl = "https://login.microsoftonline.com/common/oauth2/v2.0/authorize?" +
        "client_id=" + encodeURIComponent(clientId) +
        "&response_type=code" +
        "&redirect_uri=" + encodeURIComponent(publicUrl + "/oauth/microsoft/callback") +
        "&scope=" + encodeURIComponent("openid profile email User.Read") +
        "&state=" + encodeURIComponent(state + "|" + returnUrl);
      return new Response(null, { status: 302, headers: { "Location": msAuthUrl } });
    }

    // ========== Microsoft OAuth 回调 ==========
    if (path === "/oauth/microsoft/callback") {
      const code = url.searchParams.get("code");
      const fullState = url.searchParams.get("state") || "default|" + ALLOW_ORIGINS[0];
      const stateParts = fullState.split("|");
      const state = stateParts[0] || "default";
      const returnUrl = safeReturnUrl(stateParts.slice(1).join("|") || ALLOW_ORIGINS[0]);

      if (!code) {
        const redirectUrl = returnUrl + "/login?oauth_error=" + encodeURIComponent("授权被取消");
        return new Response(null, { status: 302, headers: { "Location": redirectUrl } });
      }

      try {
        const clientId = process.env.MICROSOFT_OAUTH_CLIENT_ID;
        const clientSecret = process.env.MICROSOFT_OAUTH_CLIENT_SECRET;

        // 1. 用 code 换取 access_token
        const publicUrl = (process.env.PUBLIC_URL || url.origin).replace(/\/+$/, "");
        const tokenRes = await fetch("https://login.microsoftonline.com/common/oauth2/v2.0/token", {
          method: "POST",
          headers: { "Content-Type": "application/x-www-form-urlencoded" },
          body: new URLSearchParams({
            client_id: clientId,
            client_secret: clientSecret,
            code: code,
            redirect_uri: publicUrl + "/oauth/microsoft/callback",
            grant_type: "authorization_code"
          }).toString()
        });
        const tokenData = await tokenRes.json();
        const accessToken = tokenData.access_token;
        if (!accessToken) throw new Error("获取 Microsoft access_token 失败: " + (tokenData.error_description || tokenData.error || JSON.stringify(tokenData)));

        // 2. 获取 Microsoft 用户信息（Graph API）
        const userRes = await fetch("https://graph.microsoft.com/v1.0/me", {
          headers: { "Authorization": "Bearer " + accessToken }
        });
        const msUser = await userRes.json();
        if (!msUser.id) throw new Error("获取 Microsoft 用户信息失败: " + (msUser.error?.message || JSON.stringify(msUser)));

        const msId = String(msUser.id);
        const msDisplayName = msUser.displayName || "";
        const msEmail = msUser.mail || msUser.userPrincipalName || "";
        const msUsernameBase = msEmail ? msEmail.split("@")[0].replace(/[^a-zA-Z0-9_]/g, "").substring(0, 30) : ("ms_" + msId.replace(/-/g, "").substring(0, 25));

        if (!msUsernameBase) throw new Error("无法获取有效的 Microsoft 用户名");

        // 3. 查找是否已有该 OAuth 用户
        const { data: lookupData } = await execTurso(
          "SELECT id, review_status FROM users WHERE oauth_provider='microsoft' AND oauth_id=?",
          [msId]
        );
        const lookupResult = lookupData.results?.[0];
        let existingUsername = "";
        let existingStatus = "";

        if (lookupResult && lookupResult.type !== "error") {
          const inner = lookupResult.response?.result || lookupResult.response?.results || {};
          const rows = inner.rows || [];
          if (rows.length > 0) {
            existingUsername = typeof rows[0][0] === "object" && "value" in rows[0][0] ? rows[0][0].value : rows[0][0];
            existingStatus = typeof rows[0][1] === "object" && "value" in rows[0][1] ? rows[0][1].value : rows[0][1];
          }
        }

        const now = new Date().toISOString();

        if (existingStatus === "approved") {
          const token = crypto.randomUUID ? crypto.randomUUID() : (Date.now().toString(36) + Math.random().toString(36).substring(2, 15));
          const expiresAt = new Date(Date.now() + 15 * 60 * 1000).toISOString();
          await execTurso(
            "INSERT INTO oauth_tokens (token, username, oauth_id, provider, created_at, expires_at) VALUES (?,?,?,?,?,?)",
            [token, existingUsername, msId, "microsoft", now, expiresAt]
          );
          let msCountry = "";
          try { msCountry = await resolveCountryCode(req); } catch (e) {}
          const redirectUrl = returnUrl + "/login?oauth_token=" + encodeURIComponent(token) + "&state=" + encodeURIComponent(state) + (String(msCountry).toUpperCase() === "CN" ? "&region=CN" : "");
          return new Response(null, { status: 302, headers: { "Location": redirectUrl } });
        } else if (existingStatus === "pending") {
          const redirectUrl = returnUrl + "/login?oauth_pending=1&username=" + encodeURIComponent(existingUsername) + "&state=" + encodeURIComponent(state);
          return new Response(null, { status: 302, headers: { "Location": redirectUrl } });
        }

        // 4. 新用户 → 检查用户名是否被占用
        const { data: nameCheck } = await execTurso(
          "SELECT id FROM users WHERE id=?",
          [msUsernameBase]
        );
        const nameResult = nameCheck.results?.[0];
        let finalUsername = msUsernameBase;
        if (nameResult && nameResult.type !== "error") {
          const inner = nameResult.response?.result || nameResult.response?.results || {};
          if ((inner.rows || []).length > 0) {
            finalUsername = "ms_" + msId.replace(/-/g, "").substring(0, 30);
          }
        }

        // 5. 创建注册申请
        const regId = crypto.randomUUID ? crypto.randomUUID() : (Date.now().toString(36) + Math.random().toString(36).substring(2, 15));
        await execTurso(
          "INSERT OR REPLACE INTO registrations (id, username, password_hash, full_name, birthdate, country, province, city, referrer, review_status, oauth_provider, oauth_id, oauth_email, oauth_avatar, created_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
          [regId, finalUsername, "", msDisplayName, "", "", "", "", "", "pending", "microsoft", msId, msEmail, "", now]
        );

        await execTurso(
          "INSERT INTO users (id, password_hash, full_name, review_status, oauth_provider, oauth_id, created_at, updated_at) VALUES (?,?,?,?,?,?,?,?) ON CONFLICT(id) DO UPDATE SET oauth_provider=EXCLUDED.oauth_provider, oauth_id=EXCLUDED.oauth_id, updated_at=EXCLUDED.updated_at",
          [finalUsername, "", msDisplayName, "pending", "microsoft", msId, now, now]
        );

        const redirectUrl = returnUrl + "/login?oauth_pending=1&username=" + encodeURIComponent(finalUsername) + "&state=" + encodeURIComponent(state);
        return new Response(null, { status: 302, headers: { "Location": redirectUrl } });

      } catch (e) {
        const redirectUrl = returnUrl + "/login?oauth_error=" + encodeURIComponent(e.message || "Microsoft OAuth 处理失败");
        return new Response(null, { status: 302, headers: { "Location": redirectUrl } });
      }
    }

    // 检测 Microsoft 系列邮箱域名（Outlook/Hotmail/Live/MSN），Mailtrap 无法投递，需降级为手动模式
    function isMicrosoftEmail(email) {
      const domain = (email || "").split("@")[1]?.toLowerCase() || "";
      if (!domain) return false;
      const msDomains = [
        "outlook.com", "outlook.jp", "outlook.fr", "outlook.de", "outlook.co.uk",
        "outlook.co.jp", "outlook.kr", "outlook.in", "outlook.com.br", "outlook.com.au",
        "hotmail.com", "hotmail.co.uk", "hotmail.fr", "hotmail.de", "hotmail.co.jp",
        "hotmail.it", "hotmail.es", "hotmail.com.br",
        "live.com", "live.co.uk", "live.fr", "live.de", "live.jp", "live.cn",
        "msn.com", "windowslive.com", "passport.com"
      ];
      return msDomains.some(function(d) { return domain === d || domain.endsWith("." + d); });
    }

    // ========== 验证邮件模板 ==========
    const FORWARD_MAILBOX = "yuguoemail@yuconemail.cc.cd";
    const MAIL_FROM = { email: "hello@yuguojinrongemail.cc.cd", name: "玉国金融" };
    const mailShell = function(title, subtitle, inner) {
      return '<!DOCTYPE html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"></head>' +
        '<body style="margin:0;padding:0;background:#f5f0e8;">' +
        '<table width="100%" cellpadding="0" cellspacing="0" style="background:#f5f0e8;padding:36px 12px;">' +
        '<tr><td align="center">' +
        '<table width="100%" cellpadding="0" cellspacing="0" style="max-width:480px;background:#fff;border-radius:14px;overflow:hidden;box-shadow:0 6px 28px rgba(0,0,0,0.10);">' +
        '<tr><td style="background:linear-gradient(135deg,#1a1a2e 0%,#16213e 100%);padding:30px 32px;text-align:center;">' +
        '<div style="font-size:26px;font-weight:700;color:#c9a227;letter-spacing:2px;">玉国金融</div>' +
        '<div style="font-size:12px;color:#8b95a7;margin-top:6px;letter-spacing:1.5px;">YUGUO FINANCE</div>' +
        '</td></tr>' +
        '<tr><td style="padding:32px 32px 24px;">' +
        '<p style="font-size:17px;color:#222;margin:0 0 6px;font-weight:600;">' + title + '</p>' +
        '<p style="font-size:13px;color:#777;line-height:1.8;margin:0 0 24px;">' + subtitle + '</p>' +
        inner +
        '</td></tr>' +
        '<tr><td style="background:#fafafa;padding:16px 32px;text-align:center;border-top:1px solid #eee;">' +
        '<div style="font-size:11px;color:#aaa;line-height:1.7;">此邮件由系统自动发送，请勿直接回复<br>玉国金融 © ' + new Date().getFullYear() + '</div>' +
        '</td></tr>' +
        '</table></td></tr></table></body></html>';
    };
    // 模式一：直接下发 6 位验证码（按类型使用精美 HTML 模板：register/bind/delete/reset）
    const buildCodeEmail = function(code, username, type) {
      return codeEmailHtml(type || "bind", code, username);
    };
    const buildCodeEmailText = function(code, username, type) {
      return codeEmailText(type || "bind", code, username);
    };
    // 模式二：邮箱无法直接投递时，引导用户用本人邮箱转发/发送到收件邮箱（不含正常验证码）
    const buildForwardEmail = function(username, email) {
      const inner =
        '<table width="100%" cellpadding="0" cellspacing="0" style="background:#eef6ff;border:1px solid #9ec5fe;border-radius:12px;margin:0 0 22px;">' +
        '<tr><td style="padding:18px 20px;font-size:13px;color:#1b4b82;line-height:1.9;">' +
        '<strong>您的邮箱（' + email + '）暂不支持自动接收验证码。</strong><br>' +
        '请直接使用该邮箱发送一封邮件，或把本邮件转发至：<br>' +
        '<span style="font-size:15px;font-weight:700;color:#0b3d75;">' + FORWARD_MAILBOX + '</span>' +
        '</td></tr></table>' +
        '<p style="font-size:13px;color:#666;line-height:1.9;margin:0 0 6px;">操作步骤：</p>' +
        '<p style="font-size:13px;color:#666;line-height:1.9;margin:0;">1. 在邮件正文保留下面这一行：<br>' +
        '<span style="display:inline-block;margin:6px 0;padding:8px 12px;background:#f7f7f7;border-radius:6px;color:#333;">请将本邮件转发至 ' + FORWARD_MAILBOX + ' 完成玉国金融邮箱验证</span><br>' +
        '2. 回到注册页面，点击「刷新验证状态」即可自动通过。</p>';
      return mailShell("您好，" + (username || "新用户"), "需要您用本人邮箱手动完成一次验证。", inner);
    };
    const buildForwardEmailText = function(email) {
      return "您的邮箱（" + email + "）暂不支持自动接收验证码。\n\n" +
        "请使用该邮箱发送邮件或转发本邮件至：" + FORWARD_MAILBOX + "\n\n" +
        "邮件正文请保留这一行：请将本邮件转发至 " + FORWARD_MAILBOX + " 完成玉国金融邮箱验证\n\n" +
        "发送后回到注册页面点击「刷新验证状态」即可自动通过。";
    };
    // 发送邮件：返回 true 表示已投递
    const sendVerifyMail = async function(to, subject, html, text, flow) {
      const diagFlow = flow || "verify";
      if (!MAILTRAP_TOKEN) {
        recordMailDiag(diagFlow, "mailtrap", false, "to=" + to + " | Mailtrap 未配置").catch(function () {});
        throw new Error("Mailtrap 未配置");
      }
      const controller = new AbortController();
      const timer = setTimeout(function () { controller.abort(); }, 6000);
      try {
        const r = await fetch("https://send.api.mailtrap.io/api/send", {
          method: "POST",
          headers: { "Api-Token": MAILTRAP_TOKEN, "Authorization": "Bearer " + MAILTRAP_TOKEN, "Content-Type": "application/json" },
          body: JSON.stringify({ from: MAIL_FROM, to: [{ email: to }], subject: subject, html: html, text: text, category: "Email Verification" }),
          signal: controller.signal,
        });
        if (!r.ok) {
          const t = await r.text().catch(function () { return ""; });
          recordMailDiag(diagFlow, "mailtrap", false, "to=" + to + " | HTTP " + r.status + " " + t.slice(0, 160)).catch(function () {});
          throw new Error("Mailtrap HTTP " + r.status + ": " + t.slice(0, 160));
        }
        recordMailDiag(diagFlow, "mailtrap", true, "to=" + to).catch(function () {});
        return true;
      } catch (e) {
        if (e && /Abort/i.test(String(e.name || ""))) {
          recordMailDiag(diagFlow, "mailtrap", false, "to=" + to + " | timeout").catch(function () {});
          throw new Error("Mailtrap 超时");
        }
        throw e;
      } finally {
        clearTimeout(timer);
      }
    };

    // ========== 老用户绑定邮箱（发送验证码） ==========
    if (path === "/oauth/email/bind" && req.method === "POST") {
      const _badBindAct = verifyActionName("oauth:email:bind");
      if (_badBindAct) return jsonResponse({ error: _badBindAct.error, code: _badBindAct.code }, 401);
      const bindSess = await requireSession();
      if (bindSess.error) return jsonResponse({ error: bindSess.error }, 401);
      const body = await bodyJson();
      const email = body.email;
      // 只能给自己绑定邮箱，忽略客户端传入的 username，防止给任意账号换绑
      const username = String(bindSess.username || "");
      if (!username || !email) return jsonResponse({ error: "缺少 username 或 email" }, 400);
      if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(String(email))) return jsonResponse({ error: "邮箱格式不正确" }, 400);
      const emailLower = String(email).toLowerCase();
      const now = new Date().toISOString();

      const uq = await execTurso("SELECT id FROM users WHERE id=? LIMIT 1", [username]);
      const urows = uq.data?.results?.[0]?.response?.result?.rows || uq.data?.results?.[0]?.response?.results?.rows || [];
      if (urows.length === 0) return jsonResponse({ error: "用户不存在" }, 404);

      // 邮箱被其他账号占用时拒绝
      const oq = await execTurso("SELECT id FROM users WHERE email=? AND id<>? LIMIT 1", [emailLower, username]);
      const orows = oq.data?.results?.[0]?.response?.result?.rows || oq.data?.results?.[0]?.response?.results?.rows || [];
      if (orows.length > 0) return jsonResponse({ error: "该邮箱已被其他账号绑定" }, 400);
      const rq = await execTurso("SELECT username FROM registrations WHERE (email=? OR oauth_id=? OR oauth_email=?) AND username<>? LIMIT 1", [emailLower, emailLower, emailLower, username]);
      const rrows = rq.data?.results?.[0]?.response?.result?.rows || rq.data?.results?.[0]?.response?.results?.rows || [];
      if (rrows.length > 0) return jsonResponse({ error: "该邮箱已被其他账号使用" }, 400);

      const code = String(Math.floor(100000 + Math.random() * 900000));
      await execTurso(
        "INSERT OR REPLACE INTO email_bindings (email, username, code, status, created_at) VALUES (?,?,?,?,?)",
        [emailLower, username, code, "pending", now]
      );

      // 全站邮件只走 Mailtrap，失败直接报错
      if (!MAILTRAP_TOKEN) return jsonResponse({ error: "邮件服务未配置，请联系管理员" }, 502);
      try {
        await sendVerifyMail(
          emailLower,
          "玉国金融 - 绑定邮箱验证码 " + code,
          buildCodeEmail(code, username, "bind"),
          buildCodeEmailText(code, username, "bind"),
          "email_bind"
        );
      } catch (e) {
        console.error("[mailtrap]", String(e).substring(0, 200));
        return jsonResponse({ error: "验证码发送失败，请稍后重试或联系管理员" }, 502);
      }

      return jsonResponse({
        ok: true,
        mode: "code",
        mailSent: true,
        message: "验证码已发送到邮箱"
      });
    }

    // ========== 老用户绑定邮箱：查询邮箱触发器验证结果 ==========
    if (path === "/oauth/email/check-bind" && (req.method === "POST" || req.method === "GET")) {
      let bindSess;
      let email;
      if (req.method === "POST") {
        const _badCbAct = verifyActionName("oauth:email:check-bind");
        if (_badCbAct) return jsonResponse({ error: _badCbAct.error, code: _badCbAct.code }, 401);
        bindSess = _verifiedAction.sess;
        const cb = await bodyJson();
        email = cb && cb.email;
      } else {
        bindSess = await requireSessionHeader();
        email = new URL(req.url).searchParams.get("email");
      }
      if (bindSess.error) return jsonResponse({ error: bindSess.error }, 401);
      const username = String(bindSess.username || "");
      if (!username || !email) return jsonResponse({ error: "缺少参数" }, 400);
      const emailLower = email.toLowerCase();
      const bq = await execTurso("SELECT status FROM email_bindings WHERE username=? AND email=?", [username, emailLower]);
      const brows = bq.data?.results?.[0]?.response?.result?.rows || bq.data?.results?.[0]?.response?.results?.rows || [];
      const status = brows.length > 0 ? ((brows[0][0]?.value ?? brows[0][0]) || "") : "";
      return jsonResponse({ verified: status === "verified", status: status || "pending" });
    }

    // ========== 老用户绑定邮箱（验证验证码） ==========
    if (path === "/oauth/email/verify-bind" && req.method === "POST") {
      const _badVbAct = verifyActionName("oauth:email:verify-bind");
      if (_badVbAct) return jsonResponse({ error: _badVbAct.error, code: _badVbAct.code }, 401);
      const bindSess = await requireSession();
      if (bindSess.error) return jsonResponse({ error: bindSess.error }, 401);
      const body = await bodyJson();
      const email = body.email;
      const code = body.code;
      const username = String(bindSess.username || "");
      if (!username || !email || !code) return jsonResponse({ error: "缺少参数" }, 400);
      const emailLower = String(email).toLowerCase();
      const now = new Date().toISOString();
      const cutoff = new Date(Date.now() - 30 * 60 * 1000).toISOString();

      const bq = await execTurso(
        "SELECT code FROM email_bindings WHERE username=? AND email=? AND code=? AND status='pending' AND created_at>=?",
        [username, emailLower, String(code), cutoff]
      );
      const brows = bq.data?.results?.[0]?.response?.result?.rows || bq.data?.results?.[0]?.response?.results?.rows || [];
      if (brows.length === 0) return jsonResponse({ verified: false, error: "验证码错误或已过期" });

      await execTurso("UPDATE email_bindings SET status='verified', verified_at=? WHERE email=? AND username=?", [now, emailLower, username]);
      await execTurso("UPDATE users SET email=?, updated_at=? WHERE id=?", [emailLower, now, username]);
      await execTurso("UPDATE registrations SET email=?, oauth_id=?, oauth_email=? WHERE username=?", [emailLower, emailLower, emailLower, username]);
      // 换绑邮箱后旧会话全部作废（保留当前会话），防止旧 Token 继续接管账号
      await revokeUserSessions(username, bindSess);

      return jsonResponse({ verified: true, message: "邮箱绑定成功" });
    }

    // ========== 账号设置：信息 / 换绑邮箱人工审核 / 注销 ==========
    async function verifyAccountPassword(username, plainPassword, isLegacyDigest) {
      const plain = String(plainPassword || "");
      if (!plain) return { ok: false, error: "请重新输入密码验证" };
      const regRow = await dbOne("SELECT password_hash FROM registrations WHERE username=? AND review_status='approved' LIMIT 1", [username]);
      let stored = regRow && regRow[0] ? String(regRow[0]) : "";
      if (!stored) {
        const urow = await dbOne("SELECT password_hash FROM users WHERE id=? LIMIT 1", [username]);
        stored = urow && urow[0] ? String(urow[0]) : "";
      }
      if (!stored) return { ok: false, error: "账户不存在" };
      if (isLegacyDigest) {
        // 兼容旧版前端提交的 sha256$ 摘要（等价于口令本身，仅用于平滑过渡）
        const legacyInput = plain.indexOf("sha256$") === 0 ? plain : ("sha256$" + plain);
        let ok = false;
        if (stored.indexOf("pbkdf2$") === 0) {
          const vr = await verifyPasswordHash(legacyInput, stored, { iterations: 20000 });
          ok = !!vr.ok;
        } else if (stored.indexOf("sha256$") === 0) {
          ok = timingSafeEqual(stored, legacyInput);
        }
        return ok ? { ok: true } : { ok: false, error: "密码不正确" };
      }
      const vr = await verifyPasswordCloud(plain, stored, { kind: "user", username: username, pepper: PASSWORD_PEPPER });
      if (!vr.ok) return { ok: false, error: "密码不正确" };
      if (vr.needsUpgrade) {
        try {
          const up = await hashPasswordCloud(plain, { pepper: PASSWORD_PEPPER });
          await execTurso("UPDATE registrations SET password_hash=? WHERE username=? AND review_status='approved'", [up, username]);
          await execTurso("UPDATE users SET password_hash=?, updated_at=? WHERE id=?", [up, new Date().toISOString(), username]);
        } catch (e) {}
      }
      return { ok: true };
    }
    async function getAccountEmail(username) {
      try {
        const u = await dbOne("SELECT email FROM users WHERE id=? LIMIT 1", [username]);
        let email = u && u[0] ? String(u[0]) : "";
        if (!email) {
          const r = await dbOne("SELECT email, oauth_email, oauth_id FROM registrations WHERE username=? LIMIT 1", [username]);
          if (r) email = String(r[0] || r[1] || r[2] || "");
        }
        return email || "";
      } catch (e) { return ""; }
    }
    async function countPendingVouchers(username) {
      try {
        return await dbCount("SELECT COUNT(*) AS cnt FROM vouchers WHERE user_id=? AND status NOT IN ('已完成交易','completed','已拒绝','rejected','已关闭','closed')", [username]);
      } catch (e) { return 0; }
    }
    let _accReqReady = false;
    async function ensureAccountRequestsTable() {
      if (_accReqReady) return;
      try {
        await execTurso("CREATE TABLE IF NOT EXISTS account_requests (id TEXT PRIMARY KEY, username TEXT, type TEXT, new_email TEXT, reason TEXT, status TEXT DEFAULT 'pending', created_at TEXT, reviewed_at TEXT, reviewed_by TEXT)", []);
        _accReqReady = true;
      } catch (e) {}
    }
    async function deleteAccountData(username) {
      const stmts = [
        "DELETE FROM sessions WHERE username=?",
        "DELETE FROM oauth_tokens WHERE username=?",
        "DELETE FROM email_bindings WHERE username=?",
        "DELETE FROM user_levels WHERE user_id=?",
        "DELETE FROM user_outfits WHERE user_id=?",
        "DELETE FROM email_verifications WHERE username=?",
        "DELETE FROM users WHERE id=?",
        "DELETE FROM registrations WHERE username=?"
      ];
      for (const sql of stmts) {
        try { await execTurso(sql, [username]); } catch (e) {}
      }
    }

    // ========== 玉国个人钱包 ==========
    // 玉币是玉国国度内的虚构币（1 玉币 = 10 元人民币仅作站内换算展示，非真实货币）。
    // 用户首次进入工作台必须绑定「玉国个人身份证明文件号码 + 使用密码」后才能使用钱包；
    // 余额只能由管理员/客服在后台调整，前端不提供任何直接改余额的通道。
    const WALLET_RATE_CNY = 10;
    function _walletMaskDoc(docNo) {
      const s = String(docNo || "");
      if (!s) return "";
      if (s.length <= 4) return s.slice(0, 1) + "***";
      return s.slice(0, 2) + "****" + s.slice(-2);
    }
    async function walletLedgerAdd(userId, deltaCents, balanceAfterCents, reason, operator) {
      try {
        const id = "wl_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
        await execTurso(
          "INSERT INTO wallet_ledger (id, user_id, delta_cents, balance_after_cents, reason, operator, created_at) VALUES (?,?,?,?,?,?,?)",
          [id, String(userId), Math.round(Number(deltaCents) || 0), Math.round(Number(balanceAfterCents) || 0),
           String(reason || "").slice(0, 120), String(operator || "").slice(0, 60), new Date().toISOString()]
        );
      } catch (e) {}
    }
    async function walletSnapshot(userId) {
      const uid = String(userId || "");
      const doc = await dbOne("SELECT doc_no, holder_name, bound_at FROM yuguo_id_docs WHERE bound_user_id=? LIMIT 1", [uid]);
      if (!doc) {
        return { ok: true, bound: false, rate: WALLET_RATE_CNY, balanceCents: 0, balance: 0, rmb: 0, docNoMasked: "", holderName: "", boundAt: "", logs: [] };
      }
      const w = await dbOne("SELECT balance_cents FROM wallet_accounts WHERE user_id=? LIMIT 1", [uid]);
      const cents = Math.max(0, parseInt(w ? w[0] : 0, 10) || 0);
      let logs = [];
      try {
        const rows = await dbAll("SELECT delta_cents, balance_after_cents, reason, created_at FROM wallet_ledger WHERE user_id=? ORDER BY created_at DESC LIMIT 50", [uid]);
        logs = rows.map(function (r) {
          const dc = parseInt(r[0], 10) || 0;
          const ba = parseInt(r[1], 10) || 0;
          return { deltaCents: dc, delta: dc / 100, balanceAfterCents: ba, balanceAfter: ba / 100, reason: String(r[2] || ""), createdAt: String(r[3] || "") };
        });
      } catch (e) {}
      const bal = cents / 100;
      return {
        ok: true, bound: true, rate: WALLET_RATE_CNY,
        balanceCents: cents,
        balance: Math.round(bal * 100) / 100,
        rmb: Math.round(bal * WALLET_RATE_CNY * 100) / 100,
        docNoMasked: _walletMaskDoc(doc[0]),
        holderName: String(doc[1] || ""),
        boundAt: String(doc[2] || ""),
        logs: logs
      };
    }

    if (path === "/wallet/info" && req.method === "POST") {
      const bad = verifyActionName("api:wallet/info");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      return jsonResponse(await walletSnapshot(s.username));
    }

    if (path === "/wallet/bind" && req.method === "POST") {
      const bad = verifyActionName("api:wallet/bind");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const userId = String(s.username || "");
      const body = await bodyJson();
      const docNo = String((body && body.docNo) || "").trim();
      const docPassword = String((body && body.docPassword) || "");
      if (!docNo) return jsonResponse({ error: "请输入玉国个人身份证明文件号码" }, 400);
      if (docNo.length > 64) return jsonResponse({ error: "身份证明文件号码格式不正确" }, 400);
      if (!docPassword) return jsonResponse({ error: "请输入玉国个人身份证明文件使用密码" }, 400);
      if (await guardRate("wallet_bind:" + userId, 10, 600)) {
        return jsonResponse({ error: "尝试次数过多，请 10 分钟后再试" }, 429);
      }
      const doc = await dbOne("SELECT doc_no, pw_hash, bound_user_id, status FROM yuguo_id_docs WHERE doc_no=?", [docNo]);
      if (!doc || String(doc[3] || "active") === "revoked") {
        logAudit("WALLET_BIND", userId, "yuguo_id_docs", docNo, "绑定失败：身份证明文件不存在", "/wallet/bind", "", "failed");
        return jsonResponse({ error: "玉国个人身份证明文件号码不存在，请联系客服登记" }, 400);
      }
      const boundTo = String(doc[2] || "");
      if (boundTo && boundTo !== userId) {
        logAudit("WALLET_BIND", userId, "yuguo_id_docs", docNo, "绑定失败：文件已绑定其他账号", "/wallet/bind", "", "failed");
        return jsonResponse({ error: "该身份证明文件已绑定其他玉国账号" }, 409);
      }
      const vr = await verifyPasswordHash(docPassword, String(doc[1] || ""));
      if (!vr.ok) {
        logAudit("WALLET_BIND", userId, "yuguo_id_docs", docNo, "绑定失败：使用密码错误", "/wallet/bind", "", "failed");
        return jsonResponse({ error: "玉国个人身份证明文件使用密码错误" }, 400);
      }
      // 一个玉国账号只能绑定一份身份证明文件
      const myDoc = await dbOne("SELECT doc_no FROM yuguo_id_docs WHERE bound_user_id=? LIMIT 1", [userId]);
      if (myDoc && String(myDoc[0]) !== docNo) {
        return jsonResponse({ error: "当前账号已绑定其他玉国个人身份证明文件，如需更换请联系客服" }, 409);
      }
      const now = new Date().toISOString();
      if (boundTo !== userId) {
        // 条件更新：只有仍未绑定时才写入，避免并发下重复绑定
        await execTurso(
          "UPDATE yuguo_id_docs SET bound_user_id=?, bound_at=?, updated_at=? WHERE doc_no=? AND (bound_user_id='' OR bound_user_id IS NULL)",
          [userId, now, now, docNo]
        );
        const chk = await dbOne("SELECT bound_user_id FROM yuguo_id_docs WHERE doc_no=?", [docNo]);
        if (!chk || String(chk[0] || "") !== userId) {
          return jsonResponse({ error: "该身份证明文件已绑定其他玉国账号" }, 409);
        }
      }
      try {
        await execTurso("INSERT OR IGNORE INTO wallet_accounts (user_id, balance_cents, created_at, updated_at) VALUES (?,0,?,?)", [userId, now, now]);
      } catch (e) {}
      // 预置余额：登记身份证明文件时预设的玉币，用户首次绑定后自动入账（一次性）
      try {
        const preRow = await dbOne("SELECT preset_cents FROM yuguo_id_docs WHERE doc_no=?", [docNo]);
        const preset = Math.max(0, parseInt(preRow ? preRow[0] : 0, 10) || 0);
        if (preset > 0) {
          const wRow = await dbOne("SELECT balance_cents FROM wallet_accounts WHERE user_id=? LIMIT 1", [userId]);
          const curBal = Math.max(0, parseInt(wRow ? wRow[0] : 0, 10) || 0);
          const after = curBal + preset;
          await execTurso("UPDATE wallet_accounts SET balance_cents=?, updated_at=? WHERE user_id=?", [after, now, userId]);
          await execTurso("UPDATE yuguo_id_docs SET preset_cents=0, updated_at=? WHERE doc_no=?", [now, docNo]);
          await walletLedgerAdd(userId, preset, after, "开户预置余额", "系统");
        }
      } catch (e) {}
      logAudit("WALLET_BIND", userId, "yuguo_id_docs", docNo, "绑定玉国个人身份证明成功", "/wallet/bind", "", "ok");
      return jsonResponse(await walletSnapshot(userId));
    }

    // ========== 充值申请：用户直接提交（金额 + 玉国金融卡号 + 口令摘要），管理员审核后入账 ==========
    if (path === "/wallet/recharge-request" && req.method === "POST") {
      const bad = verifyActionName("api:wallet/recharge-request");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const userId = String(s.username || "");
      const body = await bodyJson();
      const amount = String((body && body.amount) == null ? "" : String(body.amount)).trim().slice(0, 20);
      const cardNo = String((body && body.cardNo) || "").trim().slice(0, 64);
      const pwHash = String((body && body.pwHash) || "").slice(0, 200);
      // 按需求：不做多余校验，只要求关键项非空即可提交
      if (!amount) return jsonResponse({ error: "请填写充值金额" }, 400);
      if (!cardNo) return jsonResponse({ error: "请填写玉国金融卡号" }, 400);
      if (await guardRate("recharge_req:" + userId, 10, 3600)) {
        return jsonResponse({ error: "提交过于频繁，请 1 小时后再试" }, 429);
      }
      const now = new Date().toISOString();
      const rid = "rc_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
      try {
        await execTurso("CREATE TABLE IF NOT EXISTS recharge_requests (id TEXT PRIMARY KEY, user_id TEXT NOT NULL, amount TEXT DEFAULT '', card_no TEXT DEFAULT '', pw_hash TEXT DEFAULT '', status TEXT DEFAULT 'pending', created_at TEXT, updated_at TEXT, operator TEXT DEFAULT '', note TEXT DEFAULT '')", []);
      } catch (e) {}
      const r = await execTurso(
        "INSERT INTO recharge_requests (id, user_id, amount, card_no, pw_hash, status, created_at, updated_at) VALUES (?,?,?,?,?,'pending',?,?)",
        [rid, userId, amount, cardNo, pwHash, now, now]
      );
      if (!r.ok) return jsonResponse({ error: "提交失败，请稍后重试" }, 500);
      logAudit("WALLET_RECHARGE_REQ", userId, "recharge_requests", rid, "提交充值申请：金额=" + amount, "/wallet/recharge-request", "", "ok");
      return jsonResponse({ ok: true, requestId: rid, message: "充值申请已提交，等待管理员审核" });
    }

    if (path === "/wallet/admin/recharges" && req.method === "POST") {
      const bad = verifyActionName("api:wallet/admin/recharges");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      if (s.role !== "admin") return jsonResponse({ error: "无权访问" }, 403);
      const rows = await dbAll(
        "SELECT id, user_id, amount, card_no, status, created_at, updated_at, operator, note FROM recharge_requests ORDER BY created_at DESC LIMIT 200", []
      );
      const items = (rows || []).map(function (r) {
        const card = String(r[3] || "");
        const masked = card.length > 6 ? card.slice(0, 4) + "****" + card.slice(-4) : card;
        return {
          id: String(r[0] || ""), userId: String(r[1] || ""), amount: String(r[2] || ""),
          cardMasked: masked, status: String(r[4] || "pending"), createdAt: String(r[5] || ""),
          updatedAt: String(r[6] || ""), operator: String(r[7] || ""), note: String(r[8] || "")
        };
      });
      return jsonResponse({ ok: true, items: items });
    }

    if ((path === "/wallet/admin/recharge/approve" || path === "/wallet/admin/recharge/reject") && req.method === "POST") {
      const isApprove = path.indexOf("/approve") !== -1;
      const bad = verifyActionName("api:wallet/admin/recharge/" + (isApprove ? "approve" : "reject"));
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      if (s.role !== "admin") return jsonResponse({ error: "无权操作" }, 403);
      const body = await bodyJson();
      const rid = String((body && body.id) || "").trim();
      const note = String((body && body.note) || "").trim().slice(0, 100);
      if (!rid) return jsonResponse({ error: "缺少申请编号" }, 400);
      const row = await dbOne("SELECT user_id, amount, status FROM recharge_requests WHERE id=?", [rid]);
      if (!row) return jsonResponse({ error: "申请不存在" }, 404);
      const status = String(row[2] || "pending");
      if (status !== "pending") return jsonResponse({ error: "该申请已处理（" + status + "）" }, 409);
      const now = new Date().toISOString();
      const targetUser = String(row[0] || "");
      if (!isApprove) {
        await execTurso("UPDATE recharge_requests SET status='rejected', operator=?, note=?, updated_at=? WHERE id=?", [s.username, note, now, rid]);
        logAudit("WALLET_RECHARGE_REJ", s.username, "recharge_requests", rid, "拒绝充值申请（" + targetUser + "）", path, "", "ok");
        return jsonResponse({ ok: true, status: "rejected" });
      }
      // 批准：金额（玉币）入账，复用余额调整的记账逻辑
      const amount = Number(row[1]);
      if (!isFinite(amount) || amount <= 0) {
        await execTurso("UPDATE recharge_requests SET status='rejected', operator=?, note=?, updated_at=? WHERE id=?", [s.username, "金额无效", now, rid]);
        return jsonResponse({ error: "该申请金额无效，已按拒绝处理" }, 400);
      }
      const cents = Math.round(amount * 100);
      const doc = await dbOne("SELECT doc_no FROM yuguo_id_docs WHERE bound_user_id=? LIMIT 1", [targetUser]);
      if (!doc) return jsonResponse({ error: "该用户尚未绑定玉国个人身份证明，无法入账" }, 400);
      let w = await dbOne("SELECT balance_cents FROM wallet_accounts WHERE user_id=? LIMIT 1", [targetUser]);
      if (!w) {
        try { await execTurso("INSERT OR IGNORE INTO wallet_accounts (user_id, balance_cents, created_at, updated_at) VALUES (?,0,?,?)", [targetUser, now, now]); } catch (e) {}
        w = [0];
      }
      const cur = Math.max(0, parseInt(w[0], 10) || 0);
      const after = cur + cents;
      await execTurso("UPDATE wallet_accounts SET balance_cents=?, updated_at=? WHERE user_id=?", [after, now, targetUser]);
      await walletLedgerAdd(targetUser, cents, after, "充值申请审核通过" + (note ? ("：" + note) : ""), s.username);
      await execTurso("UPDATE recharge_requests SET status='approved', operator=?, note=?, updated_at=? WHERE id=?", [s.username, note, now, rid]);
      logAudit("WALLET_RECHARGE_OK", s.username, "recharge_requests", rid, "充值申请通过 +" + (cents / 100) + " 玉币 → " + targetUser, path, "", "ok");
      return jsonResponse({ ok: true, status: "approved", balanceCents: after, balance: after / 100 });
    }

    // ========== 第三方支付：玉国个人钱包作为支付渠道，为合作站点（玉国科技官网）扣款 ==========
    if (path === "/wallet/thirdpay" && req.method === "POST") {
      const bad = verifyActionName("api:wallet/thirdpay");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const userId = String(s.username || "");
      const body = await bodyJson();
      const orderNo = String((body && body.orderNo) || "").trim().slice(0, 64);
      const product = String((body && body.product) || "").trim().slice(0, 100);
      const origin = String((body && body.origin) || "").trim().slice(0, 100);
      const amountYuan = Number(body && body.amountYuan);
      if (!orderNo) return jsonResponse({ error: "缺少订单号" }, 400);
      if (!isFinite(amountYuan) || amountYuan <= 0) return jsonResponse({ error: "支付金额不正确" }, 400);
      if (amountYuan > 1000000) return jsonResponse({ error: "支付金额超出允许范围" }, 400);
      // 1 玉币 = 10 元人民币：扣减玉币分 = 人民币元 × 10
      const coinCents = Math.round(amountYuan * 10);
      if (await guardRate("thirdpay:" + userId, 20, 600)) {
        return jsonResponse({ error: "操作过于频繁，请稍后再试" }, 429);
      }
      // 防重复支付：同一订单号只允许扣一次
      try {
        const dup = await dbOne("SELECT status FROM third_party_payments WHERE order_no=?", [orderNo]);
        if (dup) {
          return jsonResponse({ error: dup[0] === "paid" ? "该订单已支付过，请勿重复支付" : "该订单存在支付记录（" + dup[0] + "）" }, 409);
        }
      } catch (e) {}
      let w = await dbOne("SELECT balance_cents FROM wallet_accounts WHERE user_id=? LIMIT 1", [userId]);
      if (!w) return jsonResponse({ error: "您尚未开通玉国个人钱包，请先绑定身份证明文件" }, 400);
      const cur = Math.max(0, parseInt(w[0], 10) || 0);
      if (cur < coinCents) {
        return jsonResponse({
          error: "钱包余额不足：需支付 " + (coinCents / 100) + " 玉币（¥" + amountYuan.toFixed(2) + "），当前余额 " + (cur / 100) + " 玉币。请先充值。",
          code: "INSUFFICIENT_BALANCE"
        }, 400);
      }
      const now = new Date().toISOString();
      try {
        await execTurso("CREATE TABLE IF NOT EXISTS third_party_payments (order_no TEXT PRIMARY KEY, user_id TEXT NOT NULL, product TEXT DEFAULT '', amount_cny_cents INTEGER DEFAULT 0, coin_cents INTEGER DEFAULT 0, origin TEXT DEFAULT '', status TEXT DEFAULT 'paid', created_at TEXT)", []);
      } catch (e) {}
      const after = cur - coinCents;
      await execTurso("UPDATE wallet_accounts SET balance_cents=?, updated_at=? WHERE user_id=?", [after, now, userId]);
      await walletLedgerAdd(userId, -coinCents, after, "第三方支付：" + (product || "商品") + "（订单 " + orderNo + "）", origin || "thirdpay");
      await execTurso(
        "INSERT OR REPLACE INTO third_party_payments (order_no, user_id, product, amount_cny_cents, coin_cents, origin, status, created_at) VALUES (?,?,?,?,?,?,'paid',?)",
        [orderNo, userId, product, Math.round(amountYuan * 100), coinCents, origin, now]
      );
      logAudit("WALLET_THIRDPAY", userId, "third_party_payments", orderNo,
        "第三方支付 ¥" + amountYuan.toFixed(2) + "（-" + (coinCents / 100) + " 玉币）：" + (product || ""), "/wallet/thirdpay", "", "ok");
      return jsonResponse({
        ok: true, orderNo: orderNo, paidYuan: amountYuan, coinCents: coinCents,
        balanceCents: after, balance: after / 100,
        message: "支付成功：已扣款 " + (coinCents / 100) + " 玉币（¥" + amountYuan.toFixed(2) + "）"
      });
    }

    if (path === "/wallet/admin/list" && req.method === "POST") {
      const bad = verifyActionName("api:wallet/admin/list");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      if (s.role !== "admin") return jsonResponse({ error: "无权访问" }, 403);
      const rows = await dbAll(
        "SELECT d.bound_user_id, COALESCE(w.balance_cents, 0) AS balance_cents, COALESCE(w.updated_at, d.bound_at) AS updated_at, d.doc_no, d.holder_name, d.bound_at " +
        "FROM yuguo_id_docs d LEFT JOIN wallet_accounts w ON w.user_id = d.bound_user_id " +
        "WHERE d.bound_user_id IS NOT NULL AND d.bound_user_id <> '' ORDER BY d.bound_at DESC LIMIT 1000", []
      );
      const wallets = rows.map(function (r) {
        const cents = Math.max(0, parseInt(r[1], 10) || 0);
        return {
          userId: String(r[0] || ""), balanceCents: cents, balance: cents / 100, rmb: (cents / 100) * WALLET_RATE_CNY,
          updatedAt: String(r[2] || ""), docNo: String(r[3] || ""), holderName: String(r[4] || ""), boundAt: String(r[5] || "")
        };
      });
      return jsonResponse({ ok: true, rate: WALLET_RATE_CNY, wallets: wallets });
    }

    if (path === "/wallet/admin/adjust" && req.method === "POST") {
      const bad = verifyActionName("api:wallet/admin/adjust");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      if (s.role !== "admin") return jsonResponse({ error: "无权操作" }, 403);
      const body = await bodyJson();
      const username = String((body && body.username) || "").trim();
      const amount = Number((body && body.amount));
      const reason = String((body && body.reason) || "").trim().slice(0, 100);
      if (!username) return jsonResponse({ error: "缺少用户名" }, 400);
      if (!isFinite(amount) || amount === 0) return jsonResponse({ error: "请输入有效的玉币数量（可为负数表示扣减）" }, 400);
      if (Math.abs(amount) > 1000000000) return jsonResponse({ error: "数量超出允许范围" }, 400);
      const cents = Math.round(amount * 100);
      const doc = await dbOne("SELECT doc_no FROM yuguo_id_docs WHERE bound_user_id=? LIMIT 1", [username]);
      if (!doc) return jsonResponse({ error: "该用户尚未绑定玉国个人身份证明，无法调整钱包" }, 400);
      const now = new Date().toISOString();
      let w = await dbOne("SELECT balance_cents FROM wallet_accounts WHERE user_id=? LIMIT 1", [username]);
      if (!w) {
        try { await execTurso("INSERT OR IGNORE INTO wallet_accounts (user_id, balance_cents, created_at, updated_at) VALUES (?,0,?,?)", [username, now, now]); } catch (e) {}
        w = [0];
      }
      const cur = Math.max(0, parseInt(w[0], 10) || 0);
      if (cur + cents < 0) {
        return jsonResponse({ error: "余额不足，不能扣成负数（当前 " + (cur / 100) + " 玉币）" }, 400);
      }
      await execTurso("UPDATE wallet_accounts SET balance_cents=?, updated_at=? WHERE user_id=?", [cur + cents, now, username]);
      const afterRow = await dbOne("SELECT balance_cents FROM wallet_accounts WHERE user_id=? LIMIT 1", [username]);
      const after = Math.max(0, parseInt(afterRow ? afterRow[0] : cur + cents, 10) || 0);
      await walletLedgerAdd(username, cents, after, reason || (cents > 0 ? "客服充值" : "管理员扣减"), s.username);
      logAudit("WALLET_ADJUST", s.username, "wallet_accounts", username,
        "调整玉币 " + (cents >= 0 ? "+" : "") + (cents / 100) + " 玉币" + (reason ? ("：" + reason) : ""),
        "/wallet/admin/adjust", "", "ok");
      return jsonResponse({ ok: true, username: username, balanceCents: after, balance: after / 100, rmb: (after / 100) * WALLET_RATE_CNY });
    }

    if (path === "/wallet/admin/docs/list" && req.method === "POST") {
      const bad = verifyActionName("api:wallet/admin/docs/list");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      if (s.role !== "admin") return jsonResponse({ error: "无权访问" }, 403);
      const rows = await dbAll(
        "SELECT doc_no, holder_name, bound_user_id, bound_at, status, created_at, updated_at, COALESCE(preset_cents, 0) FROM yuguo_id_docs ORDER BY created_at DESC LIMIT 1000", []
      );
      const docs = rows.map(function (r) {
        const pre = Math.max(0, parseInt(r[7], 10) || 0);
        return {
          docNo: String(r[0] || ""), holderName: String(r[1] || ""), boundUserId: String(r[2] || ""),
          boundAt: String(r[3] || ""), status: String(r[4] || "active"), createdAt: String(r[5] || ""),
          updatedAt: String(r[6] || ""), presetCents: pre, preset: pre / 100
        };
      });
      return jsonResponse({ ok: true, docs: docs });
    }

    if (path === "/wallet/admin/docs/save" && req.method === "POST") {
      const bad = verifyActionName("api:wallet/admin/docs/save");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      if (s.role !== "admin") return jsonResponse({ error: "无权操作" }, 403);
      const body = await bodyJson();
      const docNo = String((body && body.docNo) || "").trim();
      const docPassword = String((body && body.docPassword) || "");
      const holderName = (body && body.holderName != null) ? String(body.holderName).trim().slice(0, 60) : null;
      const presetRaw = (body && body.presetAmount);
      const hasPreset = presetRaw !== undefined && presetRaw !== null && String(presetRaw).trim() !== "";
      let presetCents = null;
      if (hasPreset) {
        const pv = Number(presetRaw);
        if (!isFinite(pv) || pv < 0) return jsonResponse({ error: "预置玉币数量不正确" }, 400);
        if (pv > 1000000000) return jsonResponse({ error: "预置玉币数量超出范围" }, 400);
        presetCents = Math.round(pv * 100);
      }
      if (!docNo) return jsonResponse({ error: "请输入玉国个人身份证明文件号码" }, 400);
      if (docNo.length > 64) return jsonResponse({ error: "身份证明文件号码过长" }, 400);
      const now = new Date().toISOString();
      const existing = await dbOne("SELECT doc_no FROM yuguo_id_docs WHERE doc_no=?", [docNo]);
      if (existing) {
        if (!docPassword && holderName === null && presetCents === null) return jsonResponse({ error: "请填写使用密码、持有人姓名或预置玉币" }, 400);
        if (presetCents !== null) {
          const boundRow = await dbOne("SELECT bound_user_id FROM yuguo_id_docs WHERE doc_no=?", [docNo]);
          if (boundRow && String(boundRow[0] || "")) {
            return jsonResponse({ error: "该身份证明文件已绑定用户，请到「余额管理」调整余额" }, 409);
          }
        }
        if (docPassword) {
          if (docPassword.length < 4) return jsonResponse({ error: "使用密码至少 4 位" }, 400);
          const h = await hashPassword(docPassword);
          await execTurso("UPDATE yuguo_id_docs SET pw_hash=?, updated_at=? WHERE doc_no=?", [h, now, docNo]);
        }
        if (holderName !== null) {
          await execTurso("UPDATE yuguo_id_docs SET holder_name=?, updated_at=? WHERE doc_no=?", [holderName, now, docNo]);
        }
        if (presetCents !== null) {
          await execTurso("UPDATE yuguo_id_docs SET preset_cents=?, updated_at=? WHERE doc_no=?", [presetCents, now, docNo]);
        }
        logAudit("WALLET_DOC_UPDATE", s.username, "yuguo_id_docs", docNo,
          "更新玉国身份证明文件" + (docPassword ? "（含重置使用密码）" : "") + (presetCents !== null ? "（预置玉币 " + (presetCents / 100) + "）" : ""),
          "/wallet/admin/docs/save", "", "ok");
        return jsonResponse({ ok: true, updated: true, docNo: docNo });
      }
      if (docPassword.length < 4) return jsonResponse({ error: "使用密码至少 4 位" }, 400);
      const h = await hashPassword(docPassword);
      await execTurso(
        "INSERT INTO yuguo_id_docs (doc_no, pw_hash, holder_name, bound_user_id, bound_at, status, created_at, updated_at, preset_cents) VALUES (?,?,?,'','','active',?,?,?)",
        [docNo, h, holderName || "", now, now, presetCents || 0]
      );
      logAudit("WALLET_DOC_CREATE", s.username, "yuguo_id_docs", docNo,
        "新增玉国身份证明文件" + (presetCents ? "（预置玉币 " + (presetCents / 100) + "）" : ""),
        "/wallet/admin/docs/save", "", "ok");
      return jsonResponse({ ok: true, created: true, docNo: docNo, presetCents: presetCents || 0 });
    }

    if (path === "/wallet/admin/docs/delete" && req.method === "POST") {
      const bad = verifyActionName("api:wallet/admin/docs/delete");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      if (s.role !== "admin") return jsonResponse({ error: "无权操作" }, 403);
      const body = await bodyJson();
      const docNo = String((body && body.docNo) || "").trim();
      if (!docNo) return jsonResponse({ error: "缺少身份证明文件号码" }, 400);
      const doc = await dbOne("SELECT bound_user_id FROM yuguo_id_docs WHERE doc_no=?", [docNo]);
      if (!doc) return jsonResponse({ error: "身份证明文件不存在" }, 404);
      if (doc[0]) return jsonResponse({ error: "该身份证明文件已绑定用户，无法删除" }, 409);
      await execTurso("DELETE FROM yuguo_id_docs WHERE doc_no=?", [docNo]);
      logAudit("WALLET_DOC_DELETE", s.username, "yuguo_id_docs", docNo, "删除玉国身份证明文件", "/wallet/admin/docs/delete", "", "ok");
      return jsonResponse({ ok: true, deleted: true });
    }

    if (path === "/account/info" && req.method === "POST") {
      const bad = verifyActionName("api:account/info");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const email = await getAccountEmail(s.username);
      const pendingVouchers = await countPendingVouchers(s.username);
      return jsonResponse({ ok: true, username: s.username, email: email, pendingVouchers: pendingVouchers });
    }

    if (path === "/account/email/change-review" && req.method === "POST") {
      const bad = verifyActionName("api:account/email/change-review");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const body = await bodyJson();
      const email = String(body.email || "").trim().toLowerCase();
      const username = String(s.username || "");
      if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email)) return jsonResponse({ error: "邮箱格式不正确" }, 400);
      const currentEmail = (await getAccountEmail(username)).toLowerCase();
      if (email === currentEmail) return jsonResponse({ error: "新邮箱与当前邮箱相同" }, 400);
      const oq = await execTurso("SELECT id FROM users WHERE email=? AND id<>? LIMIT 1", [email, username]);
      const orows = oq.data?.results?.[0]?.response?.result?.rows || oq.data?.results?.[0]?.response?.results?.rows || [];
      if (orows.length > 0) return jsonResponse({ error: "该邮箱已被其他账号绑定" }, 400);
      const rq = await execTurso("SELECT username FROM registrations WHERE (email=? OR oauth_id=? OR oauth_email=?) AND username<>? LIMIT 1", [email, email, email, username]);
      const rrows = rq.data?.results?.[0]?.response?.result?.rows || rq.data?.results?.[0]?.response?.results?.rows || [];
      if (rrows.length > 0) return jsonResponse({ error: "该邮箱已被其他账号使用" }, 400);
      await ensureAccountRequestsTable();
      const now = new Date().toISOString();
      const id = "ar_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
      await execTurso("DELETE FROM account_requests WHERE username=? AND type='email_change' AND status='pending'", [username]);
      await execTurso("INSERT INTO account_requests (id, username, type, new_email, reason, status, created_at) VALUES (?,?,?,?,?,?,?)", [id, username, "email_change", email, "无法接收验证码", "pending", now]);
      logAudit("ACCOUNT_EMAIL_REVIEW_SUBMIT", username, "account_requests", id, "提交换绑邮箱人工审核: " + email, "/account/email/change-review", "", "ok");
      return jsonResponse({ ok: true, pendingReview: true, message: "换绑邮箱申请已提交人工审核，请等待管理员处理" });
    }

    if (path === "/account/delete/verify-password" && req.method === "POST") {
      const bad = verifyActionName("api:account/delete/verify-password");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const body = await bodyJson();
      const vr = await verifyAccountPassword(s.username, body.password || body.passwordHash, !!body.passwordHash);
      if (!vr.ok) return jsonResponse({ error: vr.error }, 400);
      const email = await getAccountEmail(s.username);
      return jsonResponse({ ok: true, email: email });
    }

    if (path === "/account/delete/send-code" && req.method === "POST") {
      const bad = verifyActionName("api:account/delete/send-code");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const body = await bodyJson();
      const vr = await verifyAccountPassword(s.username, body.password || body.passwordHash, !!body.passwordHash);
      if (!vr.ok) return jsonResponse({ error: vr.error }, 400);
      const email = (await getAccountEmail(s.username)).toLowerCase();
      if (!email) return jsonResponse({ ok: true, codeSent: false, manualReviewAvailable: true, message: "当前账号未绑定邮箱，无法发送验证码，请提交人工审核" });
      try { await execTurso("ALTER TABLE email_verifications ADD COLUMN purpose TEXT DEFAULT ''", []); } catch (e) {}
      const code = String(Math.floor(100000 + Math.random() * 900000));
      const now = new Date().toISOString();
      await execTurso(
        "INSERT OR REPLACE INTO email_verifications (email, username, password_hash, full_name, birthdate, country, province, city, referrer, code, status, purpose, created_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
        [email, s.username, "", "", "", "", "", "", "", code, "pending", "delete", now]
      );
      // 全站邮件只走 Mailtrap，失败直接报错
      if (!MAILTRAP_TOKEN) return jsonResponse({ error: "邮件服务未配置，请联系管理员" }, 502);
      try {
        await sendVerifyMail(
          email,
          "玉国金融 - 注销账号验证码 " + code,
          buildCodeEmail(code, s.username, "delete"),
          buildCodeEmailText(code, s.username, "delete"),
          "account_delete"
        );
      } catch (e) {
        return jsonResponse({ error: "验证码发送失败，请稍后重试或联系管理员" }, 502);
      }
      return jsonResponse({ ok: true, codeSent: true, email: email, message: "验证码已发送至您的邮箱" });
    }

    if (path === "/account/delete/verify-code" && req.method === "POST") {
      const bad = verifyActionName("api:account/delete/verify-code");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const body = await bodyJson();
      const vr = await verifyAccountPassword(s.username, body.password || body.passwordHash, !!body.passwordHash);
      if (!vr.ok) return jsonResponse({ error: vr.error }, 400);
      const email = (await getAccountEmail(s.username)).toLowerCase();
      const code = String(body.code || "").trim();
      if (!email || !code) return jsonResponse({ error: "缺少验证码" }, 400);
      const row = await dbOne("SELECT created_at FROM email_verifications WHERE email=? AND code=? AND status='pending' AND purpose='delete' LIMIT 1", [email, code]);
      if (!row) return jsonResponse({ error: "验证码错误或已过期" }, 400);
      const createdMs = new Date(row[0]).getTime();
      const now = new Date().toISOString();
      if (!createdMs || isNaN(createdMs) || Date.now() - createdMs > 30 * 60 * 1000) {
        await execTurso("UPDATE email_verifications SET status='expired' WHERE email=? AND purpose='delete' AND status='pending'", [email]);
        return jsonResponse({ error: "验证码已过期，请重新发送" }, 400);
      }
      await execTurso("UPDATE email_verifications SET status='verified', verified_at=? WHERE email=? AND purpose='delete'", [now, email]);
      const pendingVouchers = await countPendingVouchers(s.username);
      return jsonResponse({ ok: true, verified: true, pendingVouchers: pendingVouchers, message: "邮箱验证成功" });
    }

    if (path === "/account/delete/precheck" && req.method === "POST") {
      const bad = verifyActionName("api:account/delete/precheck");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const body = await bodyJson();
      const vr = await verifyAccountPassword(s.username, body.password || body.passwordHash, !!body.passwordHash);
      if (!vr.ok) return jsonResponse({ error: vr.error }, 400);
      const pendingVouchers = await countPendingVouchers(s.username);
      return jsonResponse({ ok: true, pendingVouchers: pendingVouchers });
    }

    if (path === "/account/delete/confirm" && req.method === "POST") {
      const bad = verifyActionName("api:account/delete/confirm");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const body = await bodyJson();
      if (String(body.confirmation || "").trim() !== "我已经确认注销") {
        return jsonResponse({ error: "确认文字不正确，请输入：我已经确认注销" }, 400);
      }
      const vr = await verifyAccountPassword(s.username, body.password || body.passwordHash, !!body.passwordHash);
      if (!vr.ok) return jsonResponse({ error: vr.error }, 400);
      const email = (await getAccountEmail(s.username)).toLowerCase();
      const code = String(body.code || "").trim();
      if (!email || !code) return jsonResponse({ error: "请先完成邮箱验证" }, 400);
      const cutoff = new Date(Date.now() - 30 * 60 * 1000).toISOString();
      const verifiedRow = await dbOne("SELECT email FROM email_verifications WHERE email=? AND code=? AND status='verified' AND purpose='delete' AND created_at>=? LIMIT 1", [email, code, cutoff]);
      if (!verifiedRow) return jsonResponse({ error: "邮箱验证已失效，请重新验证" }, 400);
      const pendingVouchers = await countPendingVouchers(s.username);
      if (pendingVouchers > 0) {
        return jsonResponse({ error: "您还有 " + pendingVouchers + " 条审核中的凭证，暂不能注销", pendingVouchers: pendingVouchers }, 400);
      }
      const username = String(s.username || "");
      await deleteAccountData(username);
      try { await execTurso("DELETE FROM email_verifications WHERE email=? AND purpose='delete'", [email]); } catch (e) {}
      logAudit("ACCOUNT_DELETED", username, "users", username, "用户自主注销账号", "/account/delete/confirm", "", "ok");
      return jsonResponse({ ok: true, deleted: true, message: "账号已注销" });
    }

    if (path === "/account/delete/submit-review" && req.method === "POST") {
      const bad = verifyActionName("api:account/delete/submit-review");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      const body = await bodyJson();
      if (String(body.confirmation || "").trim() !== "我已经确认注销") {
        return jsonResponse({ error: "确认文字不正确，请输入：我已经确认注销" }, 400);
      }
      const vr = await verifyAccountPassword(s.username, body.password || body.passwordHash, !!body.passwordHash);
      if (!vr.ok) return jsonResponse({ error: vr.error }, 400);
      const pendingVouchers = await countPendingVouchers(s.username);
      if (pendingVouchers > 0) {
        return jsonResponse({ error: "您还有 " + pendingVouchers + " 条审核中的凭证，暂不能注销", pendingVouchers: pendingVouchers }, 400);
      }
      await ensureAccountRequestsTable();
      const now = new Date().toISOString();
      const id = "ar_" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
      await execTurso("DELETE FROM account_requests WHERE username=? AND type='account_delete' AND status='pending'", [s.username]);
      await execTurso("INSERT INTO account_requests (id, username, type, new_email, reason, status, created_at) VALUES (?,?,?,?,?,?,?)", [id, s.username, "account_delete", "", "无法接收验证码", "pending", now]);
      logAudit("ACCOUNT_DELETE_REVIEW_SUBMIT", s.username, "account_requests", id, "提交注销账号人工审核", "/account/delete/submit-review", "", "ok");
      return jsonResponse({ ok: true, pendingReview: true, message: "注销账号申请已提交人工审核，请等待管理员处理" });
    }

    if (path === "/account/admin/list-requests" && req.method === "POST") {
      const bad = verifyActionName("api:account/admin/list-requests");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      if (s.role !== "admin") return jsonResponse({ error: "无权执行该操作" }, 403);
      await ensureAccountRequestsTable();
      const q = await execTurso("SELECT id, username, type, new_email, reason, status, created_at, reviewed_at, reviewed_by FROM account_requests ORDER BY created_at DESC LIMIT 500", []);
      const inner = q.data?.results?.[0]?.response?.result || q.data?.results?.[0]?.response?.results || {};
      const unwrapped = unwrapTurso(inner.cols || inner.columns, inner.rows);
      return jsonResponse({ ok: true, columns: unwrapped.columns, rows: unwrapped.rows, rowCount: unwrapped.rows.length });
    }

    if (path === "/account/admin/review-request" && req.method === "POST") {
      const bad = verifyActionName("api:account/admin/review-request");
      if (bad) return jsonResponse({ error: bad.error, code: bad.code }, 401);
      const s = await requireSession();
      if (s.error) return jsonResponse({ error: s.error, code: s.code }, 401);
      if (s.role !== "admin") return jsonResponse({ error: "无权执行该操作" }, 403);
      const body = await bodyJson();
      const id = String(body.id || "");
      const act = String(body.action || "");
      if (!id || (act !== "approve" && act !== "reject")) return jsonResponse({ error: "参数不正确" }, 400);
      await ensureAccountRequestsTable();
      const req = await dbOne("SELECT id, username, type, new_email, status FROM account_requests WHERE id=? LIMIT 1", [id]);
      if (!req) return jsonResponse({ error: "申请不存在" }, 404);
      const reqUsername = String(req[1] || "");
      const reqType = String(req[2] || "");
      const reqEmail = String(req[3] || "").toLowerCase();
      if (String(req[4] || "") !== "pending") return jsonResponse({ error: "该申请已处理" }, 400);
      const now = new Date().toISOString();
      if (act === "reject") {
        await execTurso("UPDATE account_requests SET status='rejected', reviewed_at=?, reviewed_by=? WHERE id=?", [now, s.username, id]);
        return jsonResponse({ ok: true, status: "rejected" });
      }
      if (reqType === "email_change") {
        if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(reqEmail)) return jsonResponse({ error: "新邮箱格式不正确" }, 400);
        const oq = await execTurso("SELECT id FROM users WHERE email=? AND id<>? LIMIT 1", [reqEmail, reqUsername]);
        const orows = oq.data?.results?.[0]?.response?.result?.rows || oq.data?.results?.[0]?.response?.results?.rows || [];
        if (orows.length > 0) return jsonResponse({ error: "该邮箱已被其他账号绑定" }, 400);
        const rq = await execTurso("SELECT username FROM registrations WHERE (email=? OR oauth_id=? OR oauth_email=?) AND username<>? LIMIT 1", [reqEmail, reqEmail, reqEmail, reqUsername]);
        const rrows = rq.data?.results?.[0]?.response?.result?.rows || rq.data?.results?.[0]?.response?.results?.rows || [];
        if (rrows.length > 0) return jsonResponse({ error: "该邮箱已被其他账号使用" }, 400);
        await execTurso("UPDATE users SET email=?, updated_at=? WHERE id=?", [reqEmail, now, reqUsername]);
        await execTurso("UPDATE registrations SET email=?, oauth_id=?, oauth_email=? WHERE username=?", [reqEmail, reqEmail, reqEmail, reqUsername]);
        await execTurso("UPDATE account_requests SET status='approved', reviewed_at=?, reviewed_by=? WHERE id=?", [now, s.username, id]);
        logAudit("ACCOUNT_EMAIL_REVIEW_APPROVED", s.username, "account_requests", id, "通过换绑邮箱申请: " + reqUsername + " -> " + reqEmail, "/account/admin/review-request", "", "ok");
        return jsonResponse({ ok: true, status: "approved" });
      }
      if (reqType === "account_delete") {
        const pending = await countPendingVouchers(reqUsername);
        if (pending > 0) return jsonResponse({ error: "该用户仍有 " + pending + " 条审核中的凭证，无法注销", pendingVouchers: pending }, 400);
        await deleteAccountData(reqUsername);
        await execTurso("UPDATE account_requests SET status='approved', reviewed_at=?, reviewed_by=? WHERE id=?", [now, s.username, id]);
        logAudit("ACCOUNT_DELETE_REVIEW_APPROVED", s.username, "account_requests", id, "通过注销账号申请: " + reqUsername, "/account/admin/review-request", "", "ok");
        return jsonResponse({ ok: true, status: "approved" });
      }
      return jsonResponse({ error: "未知申请类型" }, 400);
    }

    // ========== 注册强制邮箱验证（仅 Mailtrap，验证通过后再提交人工审核） ==========
    // ========== 三步注册 · 第2步：发送邮箱验证码（只传邮箱；资料在第3步随验证码一起提交） ==========
    // ========== 注册第1步：身份证明文件即时校验（号码已登记 + 使用密码正确 + 未被其他账号绑定） ==========
    if (path === "/oauth/email/doc-precheck" && req.method === "POST") {
      const body = await bodyJson();
      const docNo = String((body && body.docNo) || "").trim().slice(0, 64);
      const docPassword = typeof (body && body.docPassword) === "string" ? body.docPassword : "";
      if (!docNo) return jsonResponse({ error: "请输入玉国个人身份证明文件号码" }, 400);
      if (!docPassword) return jsonResponse({ error: "请输入玉国个人身份证明文件使用密码" }, 400);
      // 防爆破：同一 IP 10 分钟最多 10 次
      const { ip: pcIp } = getClientInfo();
      if (await guardRate("doc_precheck:" + pcIp, 10, 600)) {
        return jsonResponse({ error: "尝试次数过多，请 10 分钟后再试" }, 429);
      }
      const pcDoc = await dbOne("SELECT pw_hash, bound_user_id, status FROM yuguo_id_docs WHERE doc_no=?", [docNo]);
      if (!pcDoc || String(pcDoc[2] || "active") === "revoked") {
        logAudit("DOC_PRECHECK", "", "yuguo_id_docs", docNo, "注册校验失败：身份证明文件不存在", "/oauth/email/doc-precheck", pcIp, "failed");
        return jsonResponse({ error: "玉国个人身份证明文件号码不存在，请联系管理员登记" }, 400);
      }
      if (String(pcDoc[1] || "")) {
        logAudit("DOC_PRECHECK", "", "yuguo_id_docs", docNo, "注册校验失败：文件已绑定其他账号", "/oauth/email/doc-precheck", pcIp, "failed");
        return jsonResponse({ error: "该玉国个人身份证明文件已绑定其他玉国账号", code: "ID_DOC_TAKEN" }, 409);
      }
      const pcVr = await verifyPasswordHash(docPassword, String(pcDoc[0] || ""));
      if (!pcVr.ok) {
        logAudit("DOC_PRECHECK", "", "yuguo_id_docs", docNo, "注册校验失败：使用密码错误", "/oauth/email/doc-precheck", pcIp, "failed");
        return jsonResponse({ error: "玉国个人身份证明文件使用密码错误" }, 400);
      }
      return jsonResponse({ ok: true, message: "身份证明文件校验通过" });
    }

    if (path === "/oauth/email/apply-send-code" && req.method === "POST") {
      const { email, turnstileToken } = await bodyJson();
      if (!email) return jsonResponse({ error: "缺少邮箱地址" }, 400);
      if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(String(email))) return jsonResponse({ error: "邮箱格式不正确" }, 400);

      // 人机验证（防止脚本批量刷验证码邮件）
      const { ip: regIp } = getClientInfo();
      const tsr = await verifyTurnstile(turnstileToken, regIp);
      if (!tsr.ok) return jsonResponse({ error: tsr.error, turnstileFailed: !tsr.unavailable }, tsr.unavailable ? 503 : 403);

      const emailLower = String(email).toLowerCase();
      const now = new Date().toISOString();

      // 邮箱查重（未注册且未提交过申请）
      const { data: emailCheck } = await execTurso("SELECT id FROM users WHERE oauth_id=?", [emailLower]);
      if (emailCheck.results?.[0]?.response?.result?.rows?.length > 0) return jsonResponse({ error: "该邮箱已被注册" }, 400);
      const { data: emailRegCheck } = await execTurso("SELECT id FROM registrations WHERE oauth_email=? OR email=?", [emailLower, emailLower]);
      if (emailRegCheck.results?.[0]?.response?.result?.rows?.length > 0) return jsonResponse({ error: "该邮箱已注册或已提交注册申请" }, 400);

      if (!_registerSchemaReady) {
        _registerSchemaReady = true;
        try { await execTurso("ALTER TABLE email_verifications ADD COLUMN purpose TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE email_verifications ADD COLUMN id_document TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE email_verifications ADD COLUMN id_document_password TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE email_verifications ADD COLUMN permit_code TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE registrations ADD COLUMN id_document TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE registrations ADD COLUMN id_document_password TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE registrations ADD COLUMN permit_code TEXT DEFAULT ''", []); } catch (e) {}
      }

      const code = String(Math.floor(100000 + Math.random() * 900000));
      // 此时资料尚未填写（第3步才填），只暂存邮箱与验证码；资料字段留空，提交时由 apply 校验并回写留档
      await execTurso(
        "INSERT OR REPLACE INTO email_verifications (email, username, password_hash, full_name, birthdate, country, province, city, referrer, code, status, purpose, created_at, id_document, id_document_password, permit_code) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
        [emailLower, "", "", "", "", "", "", "", "", code, "pending", "register", now, "", "", ""]
      );

      // 只走 Mailtrap，失败直接报错
      if (!MAILTRAP_TOKEN) return jsonResponse({ error: "邮件服务未配置，请联系管理员" }, 502);
      try {
        await sendVerifyMail(
          emailLower,
          "玉国金融 - 注册邮箱验证码 " + code,
          buildCodeEmail(code, emailLower.split("@")[0], "register"),
          buildCodeEmailText(code, emailLower.split("@")[0], "register"),
          "register_code"
        );
      } catch (e) {
        console.error("[mailtrap]", String(e).substring(0, 200));
        return jsonResponse({ error: "验证码发送失败，请稍后重试或联系管理员" }, 502);
      }

      return jsonResponse({ ok: true, email: emailLower, message: "验证码已发送到您的邮箱" });
    }

    // ========== 三步注册 · 第3步：校验验证码 + 提交全部资料（人工审核注册申请） ==========
    if (path === "/oauth/email/apply" && req.method === "POST") {
      const body = await bodyJson();
      const emailLower = String(body.email || "").trim().toLowerCase();
      const code = String(body.code || "").trim();
      if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(emailLower)) return jsonResponse({ error: "邮箱格式不正确" }, 400);
      if (!/^\d{6}$/.test(code)) return jsonResponse({ error: "请先完成邮箱验证，输入 6 位验证码" }, 400);

      // 资料完整性校验（三步流程：资料随验证码在本步一起提交）
      const username = String(body.username || "").trim();
      const password = typeof body.password === "string" ? body.password : "";
      const fullName = String(body.fullName || "").trim();
      const birthdate = String(body.birthdate || "").trim();
      const country = String(body.country || "").trim();
      const province = String(body.province || "").trim();
      const city = String(body.city || "").trim();
      const referrer = String(body.referrer || "").trim();
      const idDocument = String(body.idDocument || "").trim();
      const idDocumentPassword = typeof body.idDocumentPassword === "string" ? body.idDocumentPassword : "";
      const permitCode = String(body.permitCode || "").trim();

      if (!isValidUsername(username)) return jsonResponse({ error: "用户名只能包含中文、字母、数字、下划线、短横，长度 2-20" }, 400);
      if (!/^(?=.*[A-Za-z])(?=.*\d).{8,}$/.test(password)) return jsonResponse({ error: "密码至少 8 位，且必须同时包含字母和数字" }, 400);
      if (!idDocument) return jsonResponse({ error: "请填写玉国个人身份证明文件号码" }, 400);
      if (!idDocumentPassword) return jsonResponse({ error: "请填写玉国个人身份证明文件使用密码" }, 400);
      // 玉国允许个人行为码（保密口令）：统一 023809，由后端裁决
      if (!permitCode) return jsonResponse({ error: "请填写玉国允许个人行为码" }, 400);
      if (permitCode !== "023809") {
        return jsonResponse({ error: "玉国允许个人行为码不正确，请核对后重新输入", code: "PERMIT_CODE_INVALID" }, 403);
      }
      // 身份证明文件严格校验：必须已登记、使用密码正确、且未被其他账号绑定
      const _doc = await dbOne("SELECT pw_hash, bound_user_id, status FROM yuguo_id_docs WHERE doc_no=?", [idDocument]);
      if (!_doc || String(_doc[2] || "active") === "revoked") {
        return jsonResponse({ error: "玉国个人身份证明文件号码不存在，请联系管理员登记", code: "ID_DOC_NOT_FOUND" }, 400);
      }
      if (String(_doc[1] || "") && String(_doc[1]) !== username) {
        return jsonResponse({ error: "该玉国个人身份证明文件已绑定其他玉国账号，请更换后重试", code: "ID_DOC_TAKEN" }, 409);
      }
      const _docVr = await verifyPasswordHash(idDocumentPassword, String(_doc[0] || ""));
      if (!_docVr.ok) {
        return jsonResponse({ error: "玉国个人身份证明文件使用密码错误", code: "ID_DOC_PASSWORD_INVALID" }, 400);
      }
      const docRegistryHash = String(_doc[0] || "");

      // 校验验证码记录（发码阶段只存邮箱与验证码）
      const vrow = await dbOne(
        "SELECT created_at FROM email_verifications WHERE email=? AND code=? AND status='pending' AND purpose='register' LIMIT 1",
        [emailLower, code]
      );
      if (!vrow) return jsonResponse({ error: "验证码错误或已过期" }, 400);
      const createdMs = new Date(vrow[0]).getTime();
      if (!createdMs || isNaN(createdMs) || Date.now() - createdMs > 30 * 60 * 1000) {
        await execTurso("UPDATE email_verifications SET status='expired' WHERE email=? AND purpose='register' AND status='pending'", [emailLower]);
        return jsonResponse({ error: "验证码已过期，请重新发送" }, 400);
      }

      // 口令由后端派生（前端不参与哈希）
      const passwordHash = await hashPasswordCloud(password, { pepper: PASSWORD_PEPPER });

      // 查重
      const { data: userCheck } = await execTurso("SELECT id FROM users WHERE id=?", [username]);
      if (userCheck.results?.[0]?.response?.result?.rows?.length > 0) return jsonResponse({ error: "该用户名已被使用" }, 400);
      const { data: regCheck } = await execTurso("SELECT id FROM registrations WHERE username=?", [username]);
      if (regCheck.results?.[0]?.response?.result?.rows?.length > 0) return jsonResponse({ error: "该用户名已被使用" }, 400);
      const { data: emailCheck } = await execTurso("SELECT id FROM users WHERE oauth_id=?", [emailLower]);
      if (emailCheck.results?.[0]?.response?.result?.rows?.length > 0) return jsonResponse({ error: "该邮箱已被注册" }, 400);
      const { data: emailRegCheck } = await execTurso("SELECT id FROM registrations WHERE oauth_email=? OR email=?", [emailLower, emailLower]);
      if (emailRegCheck.results?.[0]?.response?.result?.rows?.length > 0) return jsonResponse({ error: "该邮箱已注册或已提交注册申请" }, 400);

      if (!_registerSchemaReady) {
        _registerSchemaReady = true;
        try { await execTurso("ALTER TABLE email_verifications ADD COLUMN purpose TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE email_verifications ADD COLUMN id_document TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE email_verifications ADD COLUMN id_document_password TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE email_verifications ADD COLUMN permit_code TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE registrations ADD COLUMN id_document TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE registrations ADD COLUMN id_document_password TEXT DEFAULT ''", []); } catch (e) {}
        try { await execTurso("ALTER TABLE registrations ADD COLUMN permit_code TEXT DEFAULT ''", []); } catch (e) {}
      }

      const now = new Date().toISOString();
      const regId = crypto.randomUUID ? crypto.randomUUID() : (Date.now().toString(36) + Math.random().toString(36).substring(2,15));
      await execTurso(
        "INSERT OR REPLACE INTO registrations (id, username, password_hash, full_name, birthdate, country, province, city, referrer, review_status, oauth_provider, oauth_id, oauth_email, email, created_at, id_document, id_document_password, permit_code) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
        [regId, username, passwordHash, fullName, birthdate, country, province, city, referrer, "pending", "email", emailLower, emailLower, emailLower, now, idDocument, docRegistryHash, permitCode]
      );
      await execTurso(
        "INSERT INTO users (id, password_hash, full_name, birthdate, country, province, city, referrer, review_status, oauth_provider, oauth_id, email, created_at, updated_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?) ON CONFLICT(id) DO UPDATE SET oauth_provider=EXCLUDED.oauth_provider, oauth_id=EXCLUDED.oauth_id, email=EXCLUDED.email, updated_at=EXCLUDED.updated_at",
        [username, passwordHash, fullName, birthdate, country, province, city, referrer, "pending", "email", emailLower, emailLower, now, now]
      );
      // 资料回写验证记录留档，并标记已验证
      await execTurso(
        "UPDATE email_verifications SET status='verified', verified_at=?, username=?, full_name=?, birthdate=?, country=?, province=?, city=?, referrer=?, id_document=?, id_document_password=?, permit_code=? WHERE email=? AND purpose='register'",
        [now, username, fullName, birthdate, country, province, city, referrer, idDocument, docRegistryHash, permitCode, emailLower]
      );

      // 证件已通过上方严格校验（存在 + 密码正确 + 未被他人绑定）：
      // 此处自动绑定到新账号并开通钱包，用户审核通过登录后无需再手动绑定
      let _docAutoBound = false;
      try {
        const docNow = new Date().toISOString();
        if (!String(_doc[1] || "")) {
          await execTurso(
            "UPDATE yuguo_id_docs SET bound_user_id=?, bound_at=?, updated_at=? WHERE doc_no=? AND (bound_user_id='' OR bound_user_id IS NULL)",
            [username, docNow, docNow, idDocument]
          );
          _docAutoBound = true;
        }
        if (_docAutoBound) {
          await execTurso("INSERT OR IGNORE INTO wallet_accounts (user_id, balance_cents, created_at, updated_at) VALUES (?,0,?,?)", [username, docNow, docNow]);
          logAudit("WALLET_BIND", username, "yuguo_id_docs", idDocument, "注册校验通过后自动绑定身份证明文件", "/oauth/email/apply", "", "ok");
        }
      } catch (e) { _docAutoBound = false; }

      // 不签发登录 token，等待管理员审核通过后使用注册密码登录
      return jsonResponse({
        ok: true, pendingReview: true, needReview: true, username: username, email: emailLower,
        message: "邮箱验证通过，注册申请已提交，请等待管理员审核通过后登录"
      });
    }

    // ========== 旧邮箱验证注册（验证码 / 转发降级）已关闭 ==========
    if ((path === "/oauth/email/register" || path === "/oauth/email/verify-code") && req.method === "POST") {
      return jsonResponse({ error: "邮箱验证注册已关闭，请直接提交注册申请等待管理员审核", code: "EMAIL_REG_CLOSED" }, 410);
    }
    if (path === "/oauth/email/check-register" && req.method === "GET") {
      return jsonResponse({ error: "邮箱验证注册已关闭，请直接提交注册申请等待管理员审核", code: "EMAIL_REG_CLOSED" }, 410);
    }

    // ========== Email 魔法链接验证 ==========
    if (path === "/oauth/email/verify" && req.method === "POST") {
      const { token, email, code } = await bodyJson();
      const verifyToken = code || token;
      if (!verifyToken || !email) return jsonResponse({ error: "缺少验证码或 email 参数" }, 400);

      try {
        // 1. 验证 - 支持 UUID token 和 6位验证码
        const now = new Date().toISOString();
        const isCode = /^\d{6}$/.test(verifyToken);
        const { data: tokenData } = await execTurso(
          isCode
            ? "SELECT token, oauth_id, provider, expires_at FROM oauth_tokens WHERE username=? AND provider='email' AND oauth_id=?"
            : "SELECT username, oauth_id, provider, expires_at FROM oauth_tokens WHERE token=? AND provider='email' AND oauth_id=?",
          [verifyToken, email.toLowerCase()]
        );
        const tokenResult = tokenData.results?.[0];
        if (!tokenResult || tokenResult.type === "error" || !tokenResult.response?.result?.rows?.length) {
          return jsonResponse({ error: "链接无效或已过期" }, 401);
        }
        const rows = tokenResult.response.result.rows;
        const tokenExpires = (typeof rows[0][3] === "object" && "value" in rows[0][3]) ? rows[0][3].value : rows[0][3];
        if (tokenExpires < now) return jsonResponse({ error: "链接已过期，请重新发送" }, 401);

        // 2. 删除已用的 token（用数据库中的 UUID 删除）
        const dbToken = rows[0][0];
        await execTurso("DELETE FROM oauth_tokens WHERE token=?", [dbToken]);

        const emailLower = email.toLowerCase();
        const emailUsername = emailLower.split("@")[0].replace(/[^a-zA-Z0-9_]/g, "").substring(0, 30);

        // 3. 查找是否已有该 email 注册的用户
        const { data: lookupData } = await execTurso(
          "SELECT id, review_status FROM users WHERE oauth_provider='email' AND oauth_id=?",
          [emailLower]
        );
        const lookupResult = lookupData.results?.[0];
        let existingUsername = "";
        let existingStatus = "";

        if (lookupResult && lookupResult.type !== "error") {
          const inner = lookupResult.response?.result || lookupResult.response?.results || {};
          const r = inner.rows || [];
          if (r.length > 0) {
            existingUsername = typeof r[0][0] === "object" && "value" in r[0][0] ? r[0][0].value : r[0][0];
            existingStatus = typeof r[0][1] === "object" && "value" in r[0][1] ? r[0][1].value : r[0][1];
          }
        }

        // 4. 已审核 → 发 OAuth token
        if (existingStatus === "approved") {
          const loginToken = crypto.randomUUID ? crypto.randomUUID() : (Date.now().toString(36) + Math.random().toString(36).substring(2, 15));
          const loginExpires = new Date(Date.now() + 15 * 60 * 1000).toISOString();
          await execTurso(
            "INSERT INTO oauth_tokens (token, username, oauth_id, provider, created_at, expires_at) VALUES (?,?,?,?,?,?)",
            [loginToken, existingUsername, emailLower, "email", now, loginExpires]
          );
          let emailCountry = "";
          try { emailCountry = await resolveCountryCode(req); } catch (e) {}
          return jsonResponse({
            ok: true, oauth_token: loginToken, username: existingUsername,
            regionRestricted: String(emailCountry).toUpperCase() === "CN",
            country: emailCountry || ""
          });
        }

        if (existingStatus === "pending") {
          return jsonResponse({ pending: true, username: existingUsername, message: "账户审核中" });
        }

        // 5. 新用户 → 检查用户名
        const { data: nameCheck } = await execTurso(
          "SELECT id FROM users WHERE id=?",
          [emailUsername]
        );
        const nameResult = nameCheck.results?.[0];
        let finalUsername = emailUsername;
        if (nameResult && nameResult.type !== "error") {
          const inner = nameResult.response?.result || nameResult.response?.results || {};
          if ((inner.rows || []).length > 0) {
            finalUsername = "em_" + emailLower.replace(/[^a-z0-9]/g, "").substring(0, 27);
          }
        }

        // 6. 创建注册申请
        const regId = crypto.randomUUID ? crypto.randomUUID() : (Date.now().toString(36) + Math.random().toString(36).substring(2, 15));
        await execTurso(
          "INSERT OR REPLACE INTO registrations (id, username, password_hash, full_name, birthdate, country, province, city, referrer, review_status, oauth_provider, oauth_id, oauth_email, oauth_avatar, created_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
          [regId, finalUsername, "", "", "", "", "", "", "", "pending", "email", emailLower, emailLower, "", now]
        );

        await execTurso(
          "INSERT INTO users (id, password_hash, full_name, review_status, oauth_provider, oauth_id, created_at, updated_at) VALUES (?,?,?,?,?,?,?,?) ON CONFLICT(id) DO UPDATE SET oauth_provider=EXCLUDED.oauth_provider, oauth_id=EXCLUDED.oauth_id, updated_at=EXCLUDED.updated_at",
          [finalUsername, "", "", "pending", "email", emailLower, now, now]
        );

        return jsonResponse({ pending: true, username: finalUsername, message: "注册申请已提交，请等待管理员审核" });

      } catch (e) {
        return jsonResponse({ error: "验证失败: " + (e.message || "未知错误") }, 500);
      }
    }

    // ========== 验证 OAuth Token ==========
    if (path === "/verify-oauth-token" && req.method === "POST") {
      const body = await bodyJson();
      const { token } = body;
      if (!token) return jsonResponse({ error: "缺少 token 参数" }, 400);

      const { data } = await execTurso(
        "SELECT username, provider, oauth_id, expires_at FROM oauth_tokens WHERE token=?",
        [token]
      );

      const result = data.results?.[0];
      if (!result || result.type === "error") return jsonResponse({ error: "无效的 token" }, 401);

      const inner = result.response?.result || result.response?.results || {};
      const rows = inner.rows || [];
      if (rows.length === 0) return jsonResponse({ error: "无效的 token" }, 401);

      const row = rows[0];
      const uname = typeof row[0] === "object" && "value" in row[0] ? row[0].value : row[0];
      const provider = typeof row[1] === "object" && "value" in row[1] ? row[1].value : row[1];
      const oauthId = typeof row[2] === "object" && "value" in row[2] ? row[2].value : row[2];
      const expiresAt = typeof row[3] === "object" && "value" in row[3] ? row[3].value : row[3];

      if (new Date(expiresAt) < new Date()) {
        await execTurso("DELETE FROM oauth_tokens WHERE token=?", [token]);
        return jsonResponse({ error: "token 已过期，请重新登录" }, 401);
      }

      // 一次性 token，用完销毁
      await execTurso("DELETE FROM oauth_tokens WHERE token=?", [token]);

      return jsonResponse({ ok: true, username: uname, provider: provider, oauth_id: oauthId });
    }


    return jsonResponse({ error: "未知路径" }, 404);
  } catch (e) {
    return jsonResponse({ error: e.message }, 500);
  }
}