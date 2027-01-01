// ============================================================
// security/passwords.js — 服务端口令派生与校验（单一口径）
//
// 所有口令计算都在后端完成，前端只提交明文口令（HTTPS 传输）。
// 新存储格式：pbkdf2p$<iterations>$<saltB64>$<hashB64>（对明文口令做 PBKDF2）
// 历史格式兼容：pbkdf2$（对旧前端摘要做 PBKDF2）、sha256$（旧前端摘要）、
//               64 位十六进制（旧管理员摘要）、历史明文。
// 旧格式校验成功后由调用方用 hashPassword() 重写，完成透明升级。
// ============================================================

import { pbkdf2Hash, pbkdf2Verify, sha256Hex, timingSafeEqual } from "./core.js";

export const USER_LEGACY_SALT = "jit_salt_2026#";
export const ADMIN_LEGACY_SALT = "yuguo-jr-salt-2024";
export const DEFAULT_ITERATIONS = 120000;

export async function legacyUserSecret(username, password) {
  return await sha256Hex(USER_LEGACY_SALT + String(username || "") + "#" + String(password || ""));
}

export async function legacyAdminSecret(password) {
  return await sha256Hex(ADMIN_LEGACY_SALT + String(password || ""));
}

/** 新格式：对明文口令做 PBKDF2（带服务端 pepper），前缀 pbkdf2p$。 */
export async function hashPassword(plain, options) {
  const opt = options || {};
  const iterations = Number(opt.iterations || DEFAULT_ITERATIONS);
  const h = await pbkdf2Hash(String(plain == null ? "" : plain), {
    pepper: String(opt.pepper || ""),
    iterations: iterations,
  });
  return "pbkdf2p$" + h.slice("pbkdf2$".length);
}

async function verifyPbkdf2(secret, storedWithPrefix, pepper, iterations) {
  const it = Number(iterations || DEFAULT_ITERATIONS);
  let r = await pbkdf2Verify(String(secret), storedWithPrefix, { pepper: String(pepper || ""), iterations: it });
  if (!r.ok && pepper) {
    const r2 = await pbkdf2Verify(String(secret), storedWithPrefix, { pepper: "", iterations: it });
    if (r2.ok) r = { ok: true, needsRehash: true };
  }
  return r;
}

/**
 * 校验口令。
 * @param {string} plain 明文口令
 * @param {string} stored 数据库内保存的值
 * @param {{kind?: "user"|"admin", username?: string, pepper?: string, iterations?: number}} options
 * @returns {Promise<{ok: boolean, needsUpgrade: boolean}>}
 */
export async function verifyPassword(plain, stored, options) {
  const opt = options || {};
  const p = String(plain == null ? "" : plain);
  const s = String(stored == null ? "" : stored);
  const kind = opt.kind === "admin" ? "admin" : "user";
  if (!s) return { ok: false, needsUpgrade: false };

  if (s.indexOf("pbkdf2p$") === 0) {
    const vr = await verifyPbkdf2(p, "pbkdf2$" + s.slice("pbkdf2p$".length), opt.pepper, opt.iterations);
    return { ok: !!vr.ok, needsUpgrade: !!(vr.ok && vr.needsRehash) };
  }

  const legacyHex = kind === "admin" ? await legacyAdminSecret(p) : await legacyUserSecret(opt.username, p);
  const legacyInput = kind === "admin" ? legacyHex : ("sha256$" + legacyHex);

  if (s.indexOf("pbkdf2$") === 0) {
    const vr = await verifyPbkdf2(legacyInput, s, opt.pepper, opt.iterations);
    return { ok: !!vr.ok, needsUpgrade: !!vr.ok };
  }
  if (s.indexOf("sha256$") === 0) {
    const ok = timingSafeEqual(s, legacyInput);
    return { ok: ok, needsUpgrade: ok };
  }
  if (/^[0-9a-f]{64}$/i.test(s)) {
    const ok = timingSafeEqual(s.toLowerCase(), legacyHex.toLowerCase());
    return { ok: ok, needsUpgrade: ok };
  }
  const plainOk = timingSafeEqual(s, p);
  return { ok: plainOk, needsUpgrade: plainOk };
}
