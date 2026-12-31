// ============================================================
// 玉国金融 · 验证码邮件 HTML 模板（按类型区分）
// 类型：register 注册 | bind 绑定邮箱 | delete 注销账号 | reset 重置密码
// 纯内联样式 + table 布局，兼容各邮件客户端，不依赖外部资源
// ============================================================

const SITE = "https://www.yuguojinrong.cc.cd";

function esc(str) {
  return String(str == null ? "" : str)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

const TYPES = {
  register: {
    badge: "注册验证",
    title: "注册邮箱验证码",
    accent: "#10b981",
    accentSoft: "#ecfdf5",
    icon: "✉️",
    intro: "我们收到了您的注册请求，请使用下方验证码完成邮箱验证。",
    note: "验证通过后注册申请将提交管理员人工审核，审核通过后即可使用注册的用户名和密码登录。",
    validity: "30 分钟内有效",
    action: { label: "前往注册页", url: SITE + "/login.html" },
  },
  bind: {
    badge: "邮箱绑定",
    title: "邮箱绑定验证码",
    accent: "#3b82f6",
    accentSoft: "#eff6ff",
    icon: "🔗",
    intro: "您正在为账号绑定新的邮箱地址，请使用下方验证码完成验证。",
    note: "绑定成功后，该邮箱可用于找回密码与账号安全验证。",
    validity: "30 分钟内有效",
    action: { label: "前往账号设置", url: SITE + "/account-settings.html" },
  },
  delete: {
    badge: "注销账号",
    title: "注销账号验证码",
    accent: "#ef4444",
    accentSoft: "#fef2f2",
    icon: "⚠️",
    intro: "我们收到了您注销账号的请求，请使用下方验证码完成身份验证。",
    note: "该验证码用于确认注销操作，具有不可逆风险，请勿提供给任何人。",
    validity: "30 分钟内有效",
    action: { label: "前往注销页面", url: SITE + "/account-delete.html" },
  },
  reset: {
    badge: "重置密码",
    title: "重置密码验证码",
    accent: "#f59e0b",
    accentSoft: "#fffbeb",
    icon: "🔑",
    intro: "我们收到了重置账号密码的请求，请使用下方验证码完成身份验证。",
    note: "重置成功后，请使用新密码登录；如非本人操作，请忽略本邮件。",
    validity: "15 分钟内有效",
    action: { label: "前往登录页", url: SITE + "/login.html" },
  },
};

// 纯文本版（text 字段兜底，供不支持 HTML 的邮件客户端使用）
function codeEmailText(type, code, username) {
  const t = TYPES[type] || TYPES.register;
  return [
    "您好，" + (username || "用户"),
    "",
    "您正在执行「" + t.title + "」，验证码为：",
    "",
    code,
    "",
    t.validity + " · 请勿转发给他人",
    t.note,
    "",
    "如非本人操作，请忽略本邮件。",
    "玉国金融团队",
  ].join("\n");
}

// HTML 版
function codeEmailHtml(type, code, username) {
  const t = TYPES[type] || TYPES.register;
  const year = new Date().getFullYear();
  const greeting = "您好，" + esc(username || "用户");

  return (
    '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8">' +
    '<meta name="viewport" content="width=device-width,initial-scale=1">' +
    '<meta name="x-apple-disable-message-reformatting">' +
    "</head>" +
    '<body style="margin:0;padding:0;background:#0b1226;">' +
    // 外层背景
    '<table width="100%" cellpadding="0" cellspacing="0" role="presentation" style="background:#0b1226;background-image:radial-gradient(circle at 50% 0%,#16233f 0%,#0b1226 70%);padding:44px 12px;">' +
    '<tr><td align="center">' +
    // 卡片
    '<table width="520" cellpadding="0" cellspacing="0" role="presentation" style="width:100%;max-width:520px;border-radius:18px;overflow:hidden;background:#ffffff;box-shadow:0 18px 50px rgba(0,0,0,0.45);">' +
    // 头部品牌
    '<tr><td style="background:linear-gradient(135deg,#0f172a 0%,#1e3a5f 60%,#274b76 100%);padding:30px 36px;text-align:center;">' +
    '<div style="font-size:15px;letter-spacing:6px;color:#c9a227;font-weight:700;">Y U G U O &nbsp;F I N A N C E</div>' +
    '<div style="font-size:30px;font-weight:800;color:#f4f7fb;letter-spacing:4px;margin-top:8px;">玉国金融</div>' +
    // 类型徽章
    '<div style="display:inline-block;margin-top:14px;padding:6px 18px;border-radius:999px;background:' + t.accentSoft + ";color:" + t.accent + ';font-size:13px;font-weight:700;letter-spacing:2px;border:1px solid ' + t.accent + '55;">' +
    t.icon + " " + t.badge + "</div>" +
    "</td></tr>" +
    // 正文
    '<tr><td style="padding:34px 36px 8px;">' +
    '<p style="margin:0 0 4px;font-size:18px;font-weight:700;color:#0f172a;">' + greeting + "</p>" +
    '<p style="margin:0 0 22px;font-size:14px;color:#64748b;line-height:1.8;">' + esc(t.intro) + "</p>" +
    // 验证码框
    '<table width="100%" cellpadding="0" cellspacing="0" role="presentation" style="background:' + t.accentSoft + ";border:2px dashed " + t.accent + ';border-radius:14px;margin:0 0 22px;">' +
    '<tr><td align="center" style="padding:24px 12px;">' +
    '<div style="font-size:12px;color:#94a3b8;letter-spacing:3px;margin-bottom:12px;">' + t.title + "</div>" +
    '<div style="font-size:44px;font-weight:800;color:' + t.accent + ';letter-spacing:14px;font-family:Consolas,\'Courier New\',monospace;line-height:1.2;">' + esc(code) + "</div>" +
    '<div style="font-size:12px;color:#94a3b8;margin-top:12px;">' + t.validity + " · 请勿转发给他人</div>" +
    "</td></tr></table>" +
    // 提示条
    '<table width="100%" cellpadding="0" cellspacing="0" role="presentation" style="background:#f8fafc;border:1px solid #e2e8f0;border-radius:12px;margin:0 0 22px;">' +
    '<tr><td style="padding:16px 18px;font-size:13px;color:#475569;line-height:1.9;">' +
    t.icon + " " + esc(t.note) +
    "</td></tr></table>" +
    // 操作按钮
    '<table cellpadding="0" cellspacing="0" role="presentation" style="margin:0 0 10px;"><tr>' +
    '<td style="border-radius:10px;background:' + t.accent + ';">' +
    '<a href="' + t.action.url + '" style="display:inline-block;padding:13px 30px;font-size:14px;font-weight:700;color:#ffffff;text-decoration:none;letter-spacing:1px;">' +
    t.action.label + "</a></td></tr></table>" +
    '<p style="margin:14px 0 0;font-size:12px;color:#94a3b8;line-height:1.8;">若按钮无法点击，请复制以下地址到浏览器打开：<br>' +
    '<span style="color:#64748b;word-break:break-all;">' + t.action.url + "</span></p>" +
    "</td></tr>" +
    // 安全提示
    '<tr><td style="padding:14px 36px 6px;">' +
    '<table width="100%" cellpadding="0" cellspacing="0" role="presentation" style="background:#fffbeb;border:1px solid #fde68a;border-radius:12px;">' +
    '<tr><td style="padding:14px 18px;font-size:12px;color:#92400e;line-height:1.9;">' +
    "🔒 请勿将验证码提供给任何人，包括自称客服的人。<br>" +
    "⚠️ 如非本人操作，请忽略本邮件，您的账号不会有任何变化。" +
    "</td></tr></table>" +
    "</td></tr>" +
    // 页脚
    '<tr><td style="background:#0f172a;padding:22px 36px;text-align:center;">' +
    '<div style="font-size:12px;color:#94a3b8;line-height:1.9;">此邮件由系统自动发送，请勿直接回复<br>' +
    '<a href="' + SITE + '" style="color:#c9a227;text-decoration:none;">yuguojinrong.cc.cd</a> · 玉国金融 © ' + year + "</div>" +
    "</td></tr>" +
    "</table>" +
    "</td></tr></table>" +
    "</body></html>"
  );
}

export { codeEmailHtml, codeEmailText, TYPES, SITE };
