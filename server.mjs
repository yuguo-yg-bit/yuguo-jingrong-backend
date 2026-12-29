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

const server = http.createServer(async (req, res) => {
  try {
    const body = await readBody(req);
    const request = toWebRequest(req, body);
    const pathname = new URL(request.url).pathname;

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

process.on("SIGTERM", () => {
  server.close(() => process.exit(0));
});
process.on("SIGINT", () => {
  server.close(() => process.exit(0));
});
