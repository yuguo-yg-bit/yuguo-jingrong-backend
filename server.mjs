// ============================================================
// 玉国金融 后端统一入口（Hostless / 任意 Node.js PaaS 通用）
//
// 原 Val Town 部署是每个文件一个 web val，前端分别指向三个地址。
// 这里改成单进程单端口：
//   - /game、/visit、/community                     → 游戏代理
//   - /oauth/email/forgot-password、/oauth/email/reset-password → 忘记密码代理
//   - 其余路径                                       → 主代理（val-town-proxy.js）
//
// 监听 process.env.PORT（Hostless 自动注入），地址 0.0.0.0。
// ============================================================

import http from "node:http";
import mainProxy from "./val-town-proxy.js";
import gameProxy from "./val-town-proxy-game.js";
import forgotProxy from "./val-town-proxy-forgot-password.js";

const PORT = Number(process.env.PORT || 8080);

const GAME_PATHS = new Set(["/game", "/visit", "/community"]);
const FORGOT_PATHS = new Set(["/oauth/email/forgot-password", "/oauth/email/reset-password"]);

function firstHeader(value) {
  if (Array.isArray(value)) return String(value[0] || "").split(",")[0].trim();
  return String(value || "").split(",")[0].trim();
}

function toWebRequest(req, body) {
  const host = firstHeader(req.headers["x-forwarded-host"]) || firstHeader(req.headers.host) || `127.0.0.1:${PORT}`;
  let proto = firstHeader(req.headers["x-forwarded-proto"]);
  if (!proto) {
    proto = /^(localhost|127\.|\[::1\])/i.test(host) ? "http" : "https";
  }
  const path = req.url || "/";
  const headers = new Headers();
  for (const [key, value] of Object.entries(req.headers)) {
    if (value === undefined || value === null) continue;
    if (Array.isArray(value)) {
      for (const v of value) headers.append(key, String(v));
    } else {
      headers.set(key, String(value));
    }
  }
  const init = { method: req.method || "GET", headers };
  if (req.method && req.method !== "GET" && req.method !== "HEAD") {
    init.body = body;
  }
  return new Request(`${proto}://${host}${path}`, init);
}

function readBody(req) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    req.on("data", (c) => chunks.push(c));
    req.on("end", () => resolve(Buffer.concat(chunks)));
    req.on("error", reject);
  });
}

// 读取邮件发送诊断日志（邮箱地址脱敏）
async function fetchMailDiagLogs() {
  const api = String(process.env.TURSO_API_URL || "").trim();
  const tok = String(process.env.TURSO_RW_TOKEN || "").trim();
  if (!api || !tok) return { error: "turso not configured" };
  try {
    const controller = new AbortController();
    const timer = setTimeout(function () { controller.abort(); }, 6000);
    let r;
    try {
      r = await fetch(api, {
        method: "POST",
        headers: { Authorization: "Bearer " + tok, "Content-Type": "application/json" },
        body: JSON.stringify({ requests: [{ type: "execute", stmt: { sql: "SELECT created_at, flow, provider, ok, detail FROM mail_diag_logs ORDER BY created_at DESC LIMIT 30" } }] }),
        signal: controller.signal,
      });
    } finally { clearTimeout(timer); }
    const d = await r.json().catch(function () { return {}; });
    const first = d && d.results && d.results[0];
    if (first && first.error) return { error: first.error.message || JSON.stringify(first.error) };
    const inner = (first && first.response && first.response.result) || {};
    const rows = (inner.rows || []).map(function (row) {
      return row.map(function (cell) { return (cell && typeof cell === "object" && "value" in cell) ? cell.value : cell; });
    });
    return rows.map(function (row) {
      return {
        created_at: row[0],
        flow: row[1],
        provider: row[2],
        ok: String(row[3]) === "1" || row[3] === 1,
        detail: String(row[4] || "").replace(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+/g, "***@***"),
      };
    });
  } catch (e) {
    return { error: String(e && e.name || "Error") + ": " + String(e && e.message || e).slice(0, 160) };
  }
}

// 邮件平台诊断：只做鉴权/连通性探测（发送无效请求体，不会真实发信），不返回任何密钥
async function mailDiagnose(params) {
  const mtToken = String(process.env.MAILTRAP_TOKEN || "").trim();
  async function probe(name, url, headers) {
    const start = Date.now();
    const controller = new AbortController();
    const timer = setTimeout(function () { controller.abort(); }, 5000);
    try {
      const r = await fetch(url, { method: "POST", headers: Object.assign({ "Content-Type": "application/json" }, headers), body: "{}", signal: controller.signal });
      const txt = await r.text().catch(function () { return ""; });
      return { provider: name, status: r.status, ms: Date.now() - start, body: txt.slice(0, 300) };
    } catch (e) {
      return { provider: name, status: 0, ms: Date.now() - start, error: String(e && e.name || "Error") + ": " + String(e && e.message || e).slice(0, 160) };
    } finally {
      clearTimeout(timer);
    }
  }
  const out = {
    mailtrapConfigured: !!mtToken,
    mailtrapTokenLength: mtToken.length,
    mailtrap: mtToken ? await probe("mailtrap", "https://send.api.mailtrap.io/api/send", { "Api-Token": mtToken, "Authorization": "Bearer " + mtToken }) : null,
  };
  if (params && params.get("send") === "1" && mtToken) {
    const start = Date.now();
    const controller = new AbortController();
    const timer = setTimeout(function () { controller.abort(); }, 6000);
    try {
      const r = await fetch("https://send.api.mailtrap.io/api/send", {
        method: "POST",
        headers: { "Api-Token": mtToken, "Authorization": "Bearer " + mtToken, "Content-Type": "application/json" },
        body: JSON.stringify({
          from: { email: "hello@yuguojinrongemail.cc.cd", name: "玉国金融" },
          to: [{ email: "mailcheck@example.com" }],
          subject: "玉国金融邮件通道自检",
          text: "mail channel probe (discardable)",
          category: "Email Verification",
        }),
        signal: controller.signal,
      });
      const txt = await r.text().catch(function () { return ""; });
      out.sendProbe = { provider: "mailtrap", status: r.status, ms: Date.now() - start, body: txt.slice(0, 500) };
    } catch (e) {
      out.sendProbe = { provider: "mailtrap", status: 0, ms: Date.now() - start, error: String(e && e.name || "Error") + ": " + String(e && e.message || e).slice(0, 200) };
    } finally { clearTimeout(timer); }
  }
  if (params && params.get("logs") === "1") out.mailLogs = await fetchMailDiagLogs();
  return out;
}

// 校验管理员会话（仅允许后台管理员调用诊断接口）
async function verifyAdminSessionToken(token) {
  const api = String(process.env.TURSO_API_URL || "").trim();
  const tok = String(process.env.TURSO_RW_TOKEN || "").trim();
  const t = String(token || "").trim();
  if (!api || !tok || !t) return false;
  try {
    const controller = new AbortController();
    const timer = setTimeout(function () { controller.abort(); }, 6000);
    let r;
    try {
      r = await fetch(api, {
        method: "POST",
        headers: { Authorization: "Bearer " + tok, "Content-Type": "application/json" },
        body: JSON.stringify({ requests: [{ type: "execute", stmt: { sql: "SELECT username, role, expires_at FROM sessions WHERE token=?", args: [{ type: "text", value: t }] } }] }),
        signal: controller.signal,
      });
    } finally { clearTimeout(timer); }
    if (!r.ok) return false;
    const d = await r.json().catch(function () { return {}; });
    const first = d && d.results && d.results[0];
    const inner = (first && first.response && (first.response.result || first.response.results)) || (first || {});
    const rows = inner.rows || [];
    if (!rows.length) return false;
    const cell = function (row, i) { return (row[i] && typeof row[i] === "object") ? (row[i].value ?? row[i]) : row[i]; };
    const role = String(cell(rows[0], 1) || "");
    const exp = String(cell(rows[0], 2) || "");
    if (role !== "admin") return false;
    if (exp && new Date(exp).getTime() < Date.now()) return false;
    return true;
  } catch (e) {
    return false;
  }
}

const server = http.createServer(async (req, res) => {
  try {
    const body = await readBody(req);
    const request = toWebRequest(req, body);
    const pathname = new URL(request.url).pathname;

    if (pathname === "/health/mail-diag") {
      // 管理后台诊断接口：必须携带有效的管理员会话，否则拒绝（此前无鉴权会暴露邮件通道与日志）
      const cookieMap = {};
      String(req.headers.cookie || "").split(";").forEach(function (part) {
        const i = part.indexOf("=");
        if (i > 0) cookieMap[part.slice(0, i).trim()] = decodeURIComponent(part.slice(i + 1).trim());
      });
      const adminTok = firstHeader(req.headers["x-session-token"]) || firstHeader(req.headers["x-admin-token"]) ||
        cookieMap["__Host-jit_admin_sid"] || cookieMap["jit_admin_sid"] || "";
      const isAdmin = await verifyAdminSessionToken(adminTok);
      if (!isAdmin) {
        res.writeHead(401, { "Content-Type": "application/json; charset=utf-8", "Cache-Control": "no-store" });
        res.end(JSON.stringify({ error: "需要管理员登录" }));
        return;
      }
      const data = await mailDiagnose(new URL(request.url).searchParams);
      const origin = String((req.headers && req.headers.origin) || "");
      const allowed = ["https://www.yuguojinrong.cc.cd", "https://yuguojinrong.cc.cd", "https://yuguo-yg-bit.github.io", "https://yuguoygbit.github.io"];
      const headers = { "Content-Type": "application/json; charset=utf-8", "Cache-Control": "no-store" };
      if (allowed.includes(origin)) headers["Access-Control-Allow-Origin"] = origin;
      res.writeHead(200, headers);
      res.end(JSON.stringify(data));
      return;
    }

    let handler = mainProxy;
    if (GAME_PATHS.has(pathname)) handler = gameProxy;
    else if (FORGOT_PATHS.has(pathname)) handler = forgotProxy;

    const response = await handler(request);
    const outHeaders = {};
    for (const [key, value] of response.headers) outHeaders[key] = value;

    res.writeHead(response.status || 200, outHeaders);
    if (req.method === "HEAD") {
      res.end();
      return;
    }
    const buf = Buffer.from(await response.arrayBuffer());
    res.end(buf);
  } catch (err) {
    console.error("[server] 请求处理异常:", err);
    if (!res.headersSent) {
      const ALLOW_ORIGINS = ["https://www.yuguojinrong.cc.cd", "https://yuguojinrong.cc.cd", "https://yuguo-yg-bit.github.io", "https://yuguoygbit.github.io"];
      const origin = String((req.headers && req.headers.origin) || "");
      const headers = { "Content-Type": "application/json; charset=utf-8" };
      if (ALLOW_ORIGINS.includes(origin)) {
        headers["Access-Control-Allow-Origin"] = origin;
        headers["Access-Control-Allow-Methods"] = "GET, POST, PUT, DELETE, OPTIONS";
        headers["Access-Control-Allow-Headers"] = "Content-Type, X-Auth-Token, X-Session-Token";
        headers["Vary"] = "Origin";
      }
      res.writeHead(500, headers);
    }
    res.end(JSON.stringify({ error: "服务器内部错误，请稍后重试" }));
  }
});

server.listen(PORT, "0.0.0.0", () => {
  console.log(`[server] 玉国金融后端已启动: http://0.0.0.0:${PORT}`);
});

// 免费实例 CPU 紧张时，个别异步异常不应导致整个进程退出（否则平台重启实例，出现 30~40 秒 404 窗口）
process.on("unhandledRejection", (err) => {
  try { console.error("[server] unhandledRejection:", err && err.message ? err.message : err); } catch (e) {}
});
process.on("uncaughtException", (err) => {
  try { console.error("[server] uncaughtException:", err && err.message ? err.message : err); } catch (e) {}
});

process.on("SIGTERM", () => {
  server.close(() => process.exit(0));
});
process.on("SIGINT", () => {
  server.close(() => process.exit(0));
});
