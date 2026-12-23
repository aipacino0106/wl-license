/* 看盘授权服务器 · Cloudflare Worker
 * 功能：随机密钥激活、谷歌验证器(TOTP)登录、72 小时免验证码无感登录、设备绑定（换端拒绝）、
 *       有效期（7天/1月/3月/6月/1年/永久）、到期/吊销自动失效、应用加密包按需下发（无感更新）。
 * 存储：一个 KV 命名空间，绑定名 LIC。
 * 环境变量（Secrets）：ADMIN_PASS（管理密码）、TOKEN_SECRET（令牌签名密钥，随便一长串）。
 */
const B32 = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ234567';
const DUR = { '7d': 7*86400, '1m': 30*86400, '3m': 90*86400, '6m': 180*86400, '1y': 365*86400, 'perm': 0 };
const DUR_LABEL = { '7d':'7天', '1m':'1个月', '3m':'3个月', '6m':'6个月', '1y':'1年', 'perm':'永久' };
const SESSION_MS = 72*3600*1000; // 电脑版：72 小时免验证码
const SESSION_MS_M = 7*24*3600*1000; // 手机版：7 天免验证码
const CHS = {pc:'电脑版', m:'手机版'};
const chOf = x => x === 'm' ? 'm' : 'pc';

const enc = s => new TextEncoder().encode(s);
const b64 = buf => btoa(String.fromCharCode(...new Uint8Array(buf)));
const b64url = buf => b64(buf).replace(/=+$/,'').replace(/\+/g,'-').replace(/\//g,'_');
function b32enc(bytes){let bits=0,val=0,out='';for(const b of bytes){val=(val<<8)|b;bits+=8;while(bits>=5){out+=B32[(val>>>(bits-5))&31];bits-=5;}}if(bits>0)out+=B32[(val<<(5-bits))&31];return out;}
function b32dec(str){str=(str||'').replace(/=+$/,'').toUpperCase().replace(/\s/g,'');let bits=0,val=0;const out=[];for(const c of str){const i=B32.indexOf(c);if(i<0)continue;val=(val<<5)|i;bits+=5;if(bits>=8){out.push((val>>>(bits-8))&255);bits-=8;}}return new Uint8Array(out);}
async function hmac(keyBytes,msgBytes,hash){const k=await crypto.subtle.importKey('raw',keyBytes,{name:'HMAC',hash},false,['sign']);return new Uint8Array(await crypto.subtle.sign('HMAC',k,msgBytes));}
async function totp(secretB32,step){const ctr=new Uint8Array(8);let c=step;for(let i=7;i>=0;i--){ctr[i]=c&255;c=Math.floor(c/256);}const h=await hmac(b32dec(secretB32),ctr,'SHA-1');const o=h[19]&15;const num=((h[o]&0x7f)<<24)|(h[o+1]<<16)|(h[o+2]<<8)|h[o+3];return String(num%1e6).padStart(6,'0');}
async function totpVerify(secretB32,code){const step=Math.floor(Date.now()/1000/30);code=String(code||'').trim();for(let w=-1;w<=1;w++){if(await totp(secretB32,step+w)===code)return true;}return false;}
function randKey(){const b=crypto.getRandomValues(new Uint8Array(10));return (b32enc(b).match(/.{1,4}/g)||[]).slice(0,5).join('-');}
function randSecret(){return b32enc(crypto.getRandomValues(new Uint8Array(20)));}
async function signToken(payload,secret){const p=b64url(enc(JSON.stringify(payload)));const sig=await hmac(enc(secret),enc(p),'SHA-256');return p+'.'+b64url(sig);}
async function verifyToken(token,secret){const [p,s]=String(token||'').split('.');if(!p||!s)return null;const sig=await hmac(enc(secret),enc(p),'SHA-256');if(b64url(sig)!==s)return null;try{const o=JSON.parse(atob(p.replace(/-/g,'+').replace(/_/g,'/')));return (o.exp&&o.exp<Date.now())?null:o;}catch(e){return null;}}

const J = (obj,status=200) => new Response(JSON.stringify(obj),{status,headers:{'content-type':'application/json;charset=utf-8','access-control-allow-origin':'*','access-control-allow-headers':'content-type,x-admin-pass','access-control-allow-methods':'GET,POST,OPTIONS','cache-control':'no-store'}});
const TXT = (body,ct='text/html;charset=utf-8') => new Response(body,{headers:{'content-type':ct,'access-control-allow-origin':'*','cache-control':'no-store'}});

// 密钥记录：同时写入 KV 元数据，管理后台列表一次 list 就能拿到全部记录，不再逐条读取
const putRec = (env, key, rec) => env.LIC.put('k:'+key, JSON.stringify(rec), {metadata: rec});

// ---- 访问次数限制（防暴力猜验证码 / 管理密码、防别人拿本服务器当 Gate 代理刷请求）----
// 计数放在本节点内存（不占数据库写入额度）；只有真正触发锁定时才写一条 KV 记录，让其他节点也一起锁住
const RL = new Map();
function rlHit(k, max, winMs){ const now = Date.now(); let e = RL.get(k); if(!e || now - e.t0 > winMs){ e = {t0: now, n: 0}; RL.set(k, e); } e.n++; if(RL.size > 5000){ for(const [x, v] of RL) if(now - v.t0 > 3600e3) RL.delete(x); } return e.n > max ? Math.ceil((e.t0 + winMs - now) / 1000) : 0; }
function rlPeek(k, winMs){ const e = RL.get(k); return e && Date.now() - e.t0 <= winMs ? e.n : 0; }
function rlReset(k){ RL.delete(k); }
const ipOf = req => req.headers.get('cf-connecting-ip') || req.headers.get('x-forwarded-for') || 'x';
const TOO = (sec, what) => new Response(JSON.stringify({ok:false, err:(what || '请求太频繁') + '，请 ' + (sec >= 120 ? Math.ceil(sec / 60) + ' 分钟' : sec + ' 秒') + '后再试', label:'TOO_MANY_REQUESTS', retry:sec}), {status:429, headers:{'content-type':'application/json;charset=utf-8','access-control-allow-origin':'*','retry-after':String(sec),'cache-control':'no-store'}});
async function lockGet(env, id){ const m = RL.get('lk:'+id); if(m && m.until > Date.now()) return Math.ceil((m.until - Date.now()) / 1000); try{ const v = await env.LIC.get('rl:'+id, {cacheTtl: 60}); if(v && +v > Date.now()){ RL.set('lk:'+id, {t0: Date.now(), n: 0, until: +v}); return Math.ceil((+v - Date.now()) / 1000); } }catch(e){} return 0; }
async function lockSet(env, id, ms){ const until = Date.now() + ms; RL.set('lk:'+id, {t0: Date.now(), n: 0, until}); try{ await env.LIC.put('rl:'+id, String(until), {expirationTtl: Math.max(60, Math.ceil(ms / 1000) + 5)}); }catch(e){} }
// 失败计数：窗口内失败满 max 次就锁定 lockMs（只在锁定那一刻写一次 KV）
async function failHit(env, id, max, winMs, lockMs){ const n = rlHit('f:'+id, 1e9, winMs); if(n === 0 && rlPeek('f:'+id, winMs) >= max){ rlReset('f:'+id); await lockSet(env, id, lockMs); return Math.ceil(lockMs / 1000); } return 0; }
async function loadKey(env,key){
  const raw = await env.LIC.get('k:'+key); if(!raw) return {rec:null,state:'missing'};
  const rec = JSON.parse(raw);
  if(rec.revoked) return {rec,state:'revoked'};
  if(rec.exp && Date.now()>rec.exp) return {rec,state:'expired'};
  return {rec,state:rec.device?'active':'unused'};
}

// ---- 应用版本：保留最近 5 个版本，可回滚；正文按版本号单独存放 ----
const bodyKey = id => id==='legacy' ? 'app:current' : 'app:b:'+id;
let META = {pc:{v:null, at:0}, m:{v:null, at:0}};   // 本节点内存缓存 20 秒，减少数据库读取（电脑版 / 手机版各一份）
const metaKey = ch => ch === 'm' ? 'app:meta:m' : 'app:meta';
async function readMeta(env, fresh, ch){
  ch = chOf(ch); const M = META[ch];
  if(!fresh && M.v && Date.now()-M.at < 20000) return M.v;
  let m = null; const raw = await env.LIC.get(metaKey(ch), fresh ? undefined : {cacheTtl:60});
  if(raw){ try{ m = JSON.parse(raw); }catch(e){} }
  if(!m && ch === 'pc'){ const lv = await env.LIC.get('app:ver'); if(lv !== null) m = {cur:'legacy', hist:[{id:'legacy', label:lv||'旧版', len:0, at:0}]}; }  // 兼容第一版存法
  META[ch] = {v:m, at:Date.now()}; return m;
}
async function cacheKey(env,key,id){ return b64(await hmac(enc(env.TOKEN_SECRET), enc('ck|'+key+'|'+id), 'SHA-256')); }
// 登录成功后的回复：只发版本号和本地缓存的解密钥匙；本地缓存版本不对时才附上一次性下载凭证
async function appReply(env, key, have, ch){
  const m = await readMeta(env, false, ch), cur = m && m.hist.find(h => h.id === m.cur);
  if(!cur) return {id:'', label:'', app: have === undefined ? '' : undefined};
  const out = {id:cur.id, label:cur.label, ck: await cacheKey(env,key,cur.id), need: have !== cur.id};
  if(have === undefined) out.app = (await env.LIC.get(bodyKey(cur.id))) || '';            // 兼容旧加载器
  else if(out.need) out.tk = await signToken({k:key, id:cur.id, exp:Date.now()+120000}, env.TOKEN_SECRET+'|app');
  return out;
}

async function handleAuth(env,body,req){
  const {key,device,code,have}=body||{}, ch=chOf(body&&body.ch);
  if(!key||!device) return J({ok:false,err:'缺少参数'},400);
  { const w = rlHit('auth-ip:'+ipOf(req), 20, 600e3); if(w) return TOO(w, '登录尝试太频繁'); }
  { const l = await lockGet(env, 'auth:'+key); if(l) return TOO(l, '这个密钥验证码连续输错太多次，已临时锁定'); }
  const {rec,state}=await loadKey(env,key);
  if(state==='missing') return J({ok:false,err:'密钥无效或已被删除'},403);
  if(state==='revoked') return J({ok:false,err:'密钥已被吊销'},403);
  if(state==='expired') return J({ok:false,err:'密钥已到期'},403);
  if(chOf(rec.ch)!==ch) return J({ok:false,err:'这是'+CHS[chOf(rec.ch)]+'的密钥，不能在'+CHS[ch]+'使用'},403);
  if(rec.device && rec.device!==device) return J({ok:false,err:'该密钥已在其他设备激活，无法在本设备使用'},403);
  if(!await totpVerify(rec.secret,code)){ const l = await failHit(env, 'auth:'+key, 5, 900e3, 900e3); if(l) return TOO(l, '谷歌验证码连续输错 5 次，这个密钥已临时锁定'); return J({ok:false,err:'谷歌验证码错误（连续输错 5 次会锁定 15 分钟）'},403); }
  rlReset('f:auth:'+key);
  if(!rec.device){ rec.device=device; rec.activated=Date.now(); rec.exp = DUR[rec.dur] ? rec.activated + DUR[rec.dur]*1000 : 0; await putRec(env,key,rec); }
  const texp=Date.now()+(ch==='m'?SESSION_MS_M:SESSION_MS);
  const token=await signToken({key,device,ch,exp:texp}, env.TOKEN_SECRET);
  return J({ok:true,token,texp,exp:rec.exp, ...await appReply(env,key,have,ch)});
}

async function handleSession(env,body){
  const {token,device,have}=body||{}, ch=chOf(body&&body.ch);
  const t=await verifyToken(token,env.TOKEN_SECRET);
  if(!t||t.device!==device||chOf(t.ch)!==ch) return J({ok:false,need:true});                 // 令牌过期（72 小时）→ 重新输验证码
  const {rec,state}=await loadKey(env,t.key);
  const why = {missing:'授权已被收回', revoked:'密钥已被吊销', expired:'密钥已到期'}[state] || (rec && rec.device!==device ? '该密钥已在其他设备激活' : '');
  if(why) return J({ok:false,need:true,err:why,dead:true});                 // 被删/吊销/到期/换绑 → 失效
  return J({ok:true,exp:rec.exp,texp:t.exp, ...await appReply(env,t.key,have,ch)});
}

// 程序正文：凭一次性下载凭证（2 分钟有效）直接流式返回，服务器不做任何打包处理
async function handleApp(env,url){
  const t = await verifyToken(url.searchParams.get('tk'), env.TOKEN_SECRET+'|app');
  if(!t) return J({ok:false,err:'下载凭证无效或已过期'},403);
  const body = await env.LIC.get(bodyKey(t.id), {type:'stream', cacheTtl:300});
  if(body===null) return J({ok:false,err:'版本不存在'},404);
  return new Response(body,{headers:{'content-type':'text/plain;charset=utf-8','access-control-allow-origin':'*','cache-control':'no-store'}});
}

async function handleAdmin(env,action,body){
  if(action==='gen'){
    const dur=DUR[body.dur]!==undefined?body.dur:'1m';
    const key=randKey(), secret=randSecret();
    const rec={dur,secret,created:Date.now(),device:null,activated:null,exp:null,revoked:false,label:String(body.label||'').slice(0,40),ch:chOf(body.ch)};
    await putRec(env,key,rec);
    return J({ok:true,key,secret,otpauth:otpUrl(key,rec),dur,durLabel:DUR_LABEL[dur],ch:rec.ch});
  }
  if(action==='list'){
    const out=[]; let cursor, done=false;
    while(!done){ const r=await env.LIC.list({prefix:'k:',cursor}); for(const k of r.keys){ const rec = k.metadata || JSON.parse(await env.LIC.get(k.name)); const key=k.name.slice(2);
      let state='unused'; if(rec.revoked)state='revoked'; else if(rec.exp&&Date.now()>rec.exp)state='expired'; else if(rec.device)state='active';
      out.push({key,dur:rec.dur,durLabel:DUR_LABEL[rec.dur],label:rec.label,created:rec.created,activated:rec.activated,exp:rec.exp,device:rec.device?rec.device.slice(0,8):null,ch:chOf(rec.ch),state,secret:rec.secret,otpauth:otpUrl(key,rec)}); }
      cursor=r.cursor; done=r.list_complete; }
    out.sort((a,b)=>b.created-a.created);
    return J({ok:true,keys:out,meta:await readMeta(env,true,'pc'),metaM:await readMeta(env,true,'m')});
  }
  const edit = async fn => { const raw=await env.LIC.get('k:'+body.key); if(raw){ const rec=JSON.parse(raw); fn(rec); await putRec(env,body.key,rec); } return J({ok:true}); };
  if(action==='del'){ await env.LIC.delete('k:'+body.key); return J({ok:true}); }
  if(action==='revoke') return edit(rec => { rec.revoked=!!body.on; });
  if(action==='unbind') return edit(rec => { rec.device=null; rec.activated=null; rec.exp=null; });
  if(action==='upload'){
    let app=String(body.app||''); if(app.length<100) return J({ok:false,err:'文件内容不对'},400);
    const ch = chOf(body.ch), old = await readMeta(env,true,ch), id = Date.now().toString(36)+Math.random().toString(36).slice(2,6);
    const notes = String(body.notes||'').replace(/\r/g,'').trim().slice(0,2000);
    const entry = {id, label:String(body.ver||new Date().toISOString().slice(0,16)), len:app.length, at:Date.now(), notes};
    // 版本信息写进程序：用户打开新版本时弹出更新说明（没写说明就不弹）
    const rel = '<script>window.__WL_REL='+JSON.stringify({id, ver:entry.label, notes, at:entry.at}).replace(/</g,'\\u003c')+';</script>';
    app = /<head[^>]*>/i.test(app) ? app.replace(/<head[^>]*>/i, m => m + rel) : rel + app;
    await env.LIC.put(bodyKey(id), app);
    const hist = old ? old.hist : [], curOld = old && hist.find(h => h.id === old.cur);
    const keep = [entry, ...(curOld ? [curOld] : []), ...hist.filter(h => h !== curOld)].slice(0,5);
    await env.LIC.put(metaKey(ch), JSON.stringify({cur:id, hist:keep}));
    for(const h of hist) if(!keep.includes(h)) await env.LIC.delete(bodyKey(h.id));
    META[ch] = {v:null, at:0};
    return J({ok:true,len:app.length,id});
  }
  if(action==='setver'){
    const ch = chOf(body.ch), m = await readMeta(env,true,ch); if(!m || !m.hist.some(h => h.id === body.id)) return J({ok:false,err:'版本不存在'},400);
    m.cur = body.id; await env.LIC.put(metaKey(ch), JSON.stringify(m)); META[ch] = {v:null, at:0}; return J({ok:true});
  }
  return J({ok:false,err:'未知操作'},400);
}
// ===== 双端数据同步：设备上先加密再上传，服务器只存密文（看不到内容）。按配对码派生的同步编号存一份，带版本号防止互相覆盖 =====
const SYNC_MAX = 8*1024*1024;
const sha256hex = async s => [...new Uint8Array(await crypto.subtle.digest('SHA-256', new TextEncoder().encode(s)))].map(b => b.toString(16).padStart(2,'0')).join('');
async function handleSync(env,action,body){
  body = body || {};
  const t = await verifyToken(body.token, env.TOKEN_SECRET);
  if(!t) return J({ok:false,auth:true,err:'授权登录已过期，重新打开软件输入验证码后会自动继续同步'},401);
  const sid = String(body.sid||''); if(!/^[a-f0-9]{32}$/.test(sid)) return J({ok:false,err:'同步编号格式不对'},400);
  { const w = action === 'put' ? rlHit('syp:'+sid, 60, 3600e3) : rlHit('syg:'+sid, 600, 3600e3); if(w) return TOO(w, '同步太频繁'); }
  const k = 'sy:'+sid, cur = await env.LIC.getWithMetadata(k), meta = cur && cur.metadata || null;
  if(action==='get'){
    if(!meta) return J({ok:true,v:0});
    if(+body.have === meta.v) return J({ok:true,v:meta.v,at:meta.at,dev:meta.dev,same:true});
    return J({ok:true,v:meta.v,at:meta.at,dev:meta.dev,data:cur.value});
  }
  const wh = await sha256hex('w|'+String(body.wt||''));
  if(meta && meta.wh !== wh) return J({ok:false,err:'配对码不匹配，无法写入'},403);
  if(action==='put'){
    const data = String(body.data||''); if(data.length < 20) return J({ok:false,err:'数据为空'},400);
    if(data.length > SYNC_MAX) return J({ok:false,err:'数据超过 8 MB，无法同步'},413);
    const base = +body.base || 0; if(meta && base !== meta.v) return J({ok:false,conflict:true,v:meta.v},409);
    const v = (meta ? meta.v : 0) + 1, m = {v, at:Date.now(), wh, size:data.length, dev:String(body.dev||'').slice(0,24)};
    await env.LIC.put(k, data, {metadata:m});
    return J({ok:true,v,at:m.at});
  }
  if(action==='del'){ if(meta) await env.LIC.delete(k); return J({ok:true}); }
  return J({ok:false,err:'未知操作'},400);
}
const otpUrl = (key,rec) => `otpauth://totp/${encodeURIComponent('看盘')}:${encodeURIComponent(rec.label||key)}?secret=${rec.secret}&issuer=${encodeURIComponent('看盘')}&period=30&digits=6`;

export default {
  async fetch(req,env){
    const url=new URL(req.url), p=url.pathname;
    if(p.startsWith('/ob/')) return obRoute(req, env, p, url);   // 挂单热力自带跨域预检（要放行 x-wl-tk 头），必须在通用 OPTIONS 之前
    if(req.method==='OPTIONS') return J({ok:true});
    const readJSON = async () => { try{ return await req.json(); }catch(e){ return {}; } };
    try{
      if(p==='/api/auth'&&req.method==='POST') return handleAuth(env,await readJSON(),req);
      if(p==='/api/session'&&req.method==='POST'){ const w = rlHit('ses:'+ipOf(req), 600, 3600e3); if(w) return TOO(w); return handleSession(env,await readJSON()); }
      if(p==='/api/app'&&req.method==='GET'){ const w = rlHit('app:'+ipOf(req), 60, 3600e3); if(w) return TOO(w); return handleApp(env,url); }
      if(p.startsWith('/api/sync/')&&req.method==='POST') return handleSync(env,p.slice('/api/sync/'.length),await readJSON());
      if(p.startsWith('/api/admin/')&&req.method==='POST'){
        if(!env.ADMIN_PASS) return J({ok:false,err:'服务器还没设置管理密码：请在 Cloudflare 的 Runtime variables and secrets 里添加 ADMIN_PASS'},500);
        { const ip = ipOf(req), l = await lockGet(env, 'adm:'+ip); if(l) return TOO(l, '管理密码连续输错太多次，已临时锁定');
          if(req.headers.get('x-admin-pass')!==env.ADMIN_PASS){ const L = await failHit(env, 'adm:'+ip, 5, 900e3, 900e3); if(L) return TOO(L, '管理密码连续输错 5 次，已锁定'); return J({ok:false,err:'管理密码错误（连续输错 5 次会锁定 15 分钟）'},401); }
          rlReset('f:adm:'+ip); }
        return handleAdmin(env,p.slice('/api/admin/'.length),await readJSON());
      }
      if(p==='/admin'||p==='/') return TXT(ADMIN_HTML.replace('__ORIGIN__',url.origin));
      if(p==='/loader') return TXT(LOADER_HTML.replace(/__SERVER__/g,url.origin));
      if(p==='/mloader') return TXT(MLOADER_HTML.replace(/__SERVER__/g,url.origin));
      if(p==='/m'||p.startsWith('/m/')){ const r=mobileRoute(p,url); if(r) return r; }
      if(p==='/gate'){ if(req.method==='OPTIONS') return new Response(null,{headers:{'access-control-allow-origin':'*','access-control-allow-methods':'POST','access-control-allow-headers':'content-type','access-control-max-age':'86400'}}); return gateRelay(req, env); }
      if(p==='/ai'&&req.method==='POST'){ const w = rlHit('ai:'+ipOf(req), 120, 3600e3); if(w) return TOO(w); return aiRelay(req, env); }   // 研报「AI 撰写」：转发到白名单里的 AI 服务商（Key 由用户本机提供，服务器不保存）
      if(p==='/rs'||p.startsWith('/rs/')) return rsRoute(req, env, p, url);
      if(p.startsWith('/ob/')) return obRoute(req, env, p, url);   // 挂单热力：多交易所现货订单簿（实时转发 + 7 天历史）   // 研报分享链接：上传 PDF 得到一个 24 小时有效的链接
      if(p.startsWith('/fd/')){ const w = rlHit('fd:'+ipOf(req), 120, 60e3); if(w) return TOO(w); return fdRoute(p,url); }   // 研报 B 档数据：ETF 资金流 / CFTC 持仓 / 国内仓单
      if(p.startsWith('/tv/')||p.startsWith('/cn/')){ if(req.method==='OPTIONS') return new Response(null,{headers:{'access-control-allow-origin':'*','access-control-allow-methods':'GET','access-control-max-age':'86400'}}); { const w = rlHit('tv:'+ipOf(req), 1500, 60e3); if(w) return TOO(w); } return tvRoute(p,url); }   // 看盘实时行情走这里（多图 + 弹出窗口 + 同一 Wi-Fi 下的手机共用一个 IP），只防恶意刷量，正常使用远远碰不到
      return J({ok:false,err:'not found'},404);
    }catch(e){ return J({ok:false,err:'服务器错误：'+e.message},500); }
  },
  // 挂单热力：每分钟轮流采一个品种（需要在 wrangler.toml 里配 D1 数据库和定时触发；没配时什么也不做）
  async scheduled(ev, env, ctx){ ctx.waitUntil(obCron(env, ev.scheduledTime).catch(() => {})); }
};

// 加载器模板：发给最终用户的文件（后台「下载用户加载器文件」，或直接访问 /loader）。__SERVER__ 会替换成你的 Worker 网址。
// 打开流程：验证授权（很小的请求）→ 本地有当前版本的加密缓存就直接解密运行；版本更新时才下载一次完整程序并加密存到本地。
// 本地缓存用服务器每次下发的钥匙解密：授权失效、被吊销或删除时拿不到钥匙，缓存也就打不开。
const LOADER_HTML = String.raw`<!DOCTYPE html><html lang="zh"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>看盘</title>
<link rel="preconnect" href="__SERVER__" crossorigin>
<style>html,body{margin:0;height:100%;background:#0b0e14;color:#e6e8ec;font-family:system-ui,"PingFang SC","Microsoft YaHei",sans-serif}
#lg{position:fixed;inset:0;display:flex;align-items:center;justify-content:center}
.card{width:320px;max-width:86vw;background:#151a23;border:1px solid #232a36;border-radius:16px;padding:26px 24px;box-shadow:0 20px 60px -20px #000}
.card h1{font-size:17px;margin:0 0 4px}.card p{font-size:12.5px;color:#8b93a1;margin:0 0 18px;line-height:1.6}
.card input{width:100%;box-sizing:border-box;background:#0f141c;border:1px solid #2a3340;border-radius:10px;color:#e6e8ec;font-size:15px;padding:11px 12px;margin-bottom:10px;letter-spacing:1px}
.card input:focus{outline:none;border-color:#3b82f6}
.card button{width:100%;background:#3b82f6;color:#fff;border:0;border-radius:10px;padding:12px;font-size:15px;font-weight:600;cursor:pointer}
.card button:disabled{opacity:.6}
.msg{font-size:12.5px;margin-top:10px;min-height:16px}.msg.e{color:#ef5350}.msg.k{color:#8b93a1}
.sp{display:inline-block;width:14px;height:14px;border:2px solid #3b82f6;border-top-color:transparent;border-radius:50%;animation:s .7s linear infinite;vertical-align:-2px;margin-right:6px}@keyframes s{to{transform:rotate(360deg)}}</style></head>
<body><div id="lg"><div class="card">
<h1>看盘</h1><p id="hint"><span class="sp"></span>正在连接服务器…</p>
<div id="form" style="display:none">
<input id="key" placeholder="授权密钥 XXXX-XXXX-XXXX-XXXX" autocomplete="off" spellcheck="false">
<input id="code" placeholder="谷歌验证器 6 位验证码" inputmode="numeric" maxlength="6" autocomplete="off">
<button id="go">激活 / 登录</button>
<div class="msg" id="msg"></div></div>
<button id="retry" style="display:none" onclick="location.reload()">重试</button>
</div></div>
<script>
const SERVER='__SERVER__', LS=localStorage, $=id=>document.getElementById(id);
function devId(){let d=LS.getItem('wlx-dev');if(!d){d=(crypto.randomUUID?crypto.randomUUID():Date.now()+'-'+Math.random());LS.setItem('wlx-dev',d);}return d;}
function hint(t,spin){$('hint').innerHTML=(spin?'<span class="sp"></span>':'')+t;}
function fail(t){hint(t);$('form').style.display='none';$('retry').style.display='block';}
async function post(path,body){const r=await fetch(SERVER+path,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(body)});return r.json();}
// 本地加密缓存（IndexedDB；不可用时自动退回每次下载）
const IDB={db:null,open(){return this.db||(this.db=new Promise((ok,no)=>{const r=indexedDB.open('wlx',1);r.onupgradeneeded=()=>r.result.createObjectStore('c');r.onsuccess=()=>ok(r.result);r.onerror=()=>no(r.error);}));},
  async get(k){try{const db=await this.open();return await new Promise(ok=>{const q=db.transaction('c').objectStore('c').get(k);q.onsuccess=()=>ok(q.result||null);q.onerror=()=>ok(null);});}catch(e){return null;}},
  async put(k,v){try{const db=await this.open();await new Promise(ok=>{const t=db.transaction('c','readwrite');t.objectStore('c').put(v,k);t.oncomplete=ok;t.onerror=ok;t.onabort=ok;});}catch(e){}},
  async del(k){try{const db=await this.open();await new Promise(ok=>{const t=db.transaction('c','readwrite');t.objectStore('c').delete(k);t.oncomplete=ok;t.onerror=ok;});}catch(e){}}};
const b64d=s=>Uint8Array.from(atob(s),c=>c.charCodeAt(0));
const aesKey=ck=>crypto.subtle.importKey('raw',b64d(ck),'AES-GCM',false,['encrypt','decrypt']);
async function saveApp(id,ck,app){try{const iv=crypto.getRandomValues(new Uint8Array(12));const data=await crypto.subtle.encrypt({name:'AES-GCM',iv},await aesKey(ck),new TextEncoder().encode(app));await IDB.put('app',{id,iv,data});}catch(e){}}
async function loadApp(id,ck){const c=await IDB.get('app');if(!c||c.id!==id)return null;try{return new TextDecoder().decode(await crypto.subtle.decrypt({name:'AES-GCM',iv:c.iv},await aesKey(ck),c.data));}catch(e){await IDB.del('app');return null;}}
async function getApp(r){
  if(typeof r.app==='string')return r.app;
  if(!r.id)return '';
  if(!r.need){const a=await loadApp(r.id,r.ck);if(a!==null)return a;}
  hint('正在下载最新版本…',1);
  let tk=r.tk;if(!tk){const r2=await post('/api/session',{token:LS.getItem('wlx-token'),device:devId(),have:''});tk=r2.tk;}
  const res=await fetch(SERVER+'/api/app?tk='+encodeURIComponent(tk));if(!res.ok)throw new Error('下载失败');
  const app=await res.text();await saveApp(r.id,r.ck,app);return app;
}
function run(app){if(!app){fail('管理员尚未上传看盘程序，请稍后再试');return;}document.open();document.write(app);document.close();}
async function have(){const c=await IDB.get('app');return c?c.id:'';}
function showForm(h){hint(h);$('form').style.display='block';const sk=LS.getItem('wlx-key');if(sk){$('key').value=sk;$('code').focus();}else $('key').focus();}
async function boot(){
  const token=LS.getItem('wlx-token');
  if(token){
    hint('正在验证授权…',1);
    try{const r=await post('/api/session',{token,device:devId(),have:await have()});if(r.ok){run(await getApp(r));return;}
      if(r.dead){await IDB.del('app');LS.removeItem('wlx-token');showForm(r.err+'。如有疑问请联系发放密钥的人。');return;}}
    catch(e){fail('无法连接服务器，请检查网络后重试');return;}
  }
  showForm(token?'登录已超过 72 小时，请输入谷歌验证码':'首次使用请输入授权密钥和验证码；之后 72 小时内免验证码。');
}
$('go').onclick=async()=>{
  const key=$('key').value.trim().toUpperCase(),code=$('code').value.trim(),m=$('msg'),btn=$('go');
  if(!key||!code){m.className='msg e';m.textContent='请填写密钥和验证码';return;}
  btn.disabled=true;m.className='msg k';m.innerHTML='<span class="sp"></span>验证中…';
  try{const r=await post('/api/auth',{key,device:devId(),code,have:await have()});
    if(r.ok){LS.setItem('wlx-token',r.token);LS.setItem('wlx-key',key);$('form').style.display='none';hint('正在载入…',1);run(await getApp(r));}
    else{m.className='msg e';m.textContent=r.err||'登录失败';btn.disabled=false;}
  }catch(e){m.className='msg e';m.textContent='无法连接服务器';btn.disabled=false;}
};
$('code').addEventListener('keydown',e=>{if(e.key==='Enter')$('go').click();});
boot();
</script></body></html>`;

// 管理后台（仅你使用，用管理密码进入）。__ORIGIN__ 为本 Worker 网址。
const ADMIN_HTML = String.raw`<!DOCTYPE html><html lang="zh"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>看盘 · 授权管理</title>
<style>:root{color-scheme:dark}body{margin:0;background:#0b0e14;color:#e6e8ec;font-family:system-ui,"PingFang SC","Microsoft YaHei",sans-serif;font-size:14px}
.wrap{max-width:980px;margin:0 auto;padding:18px}
h1{font-size:18px}h2{font-size:14px;color:#8b93a1;margin:22px 0 8px;font-weight:600}
.row{display:flex;gap:8px;flex-wrap:wrap;align-items:center}
input,select,button{background:#151a23;border:1px solid #2a3340;border-radius:9px;color:#e6e8ec;font-size:14px;padding:9px 11px}
button{background:#3b82f6;border-color:#3b82f6;color:#fff;font-weight:600;cursor:pointer}button.gh{background:#151a23;border-color:#2a3340;color:#e6e8ec;font-weight:500}
button:disabled{opacity:.5}
table{width:100%;border-collapse:collapse;margin-top:6px;font-size:12.5px}th,td{text-align:left;padding:7px 8px;border-bottom:1px solid #1c232e}th{color:#8b93a1;font-weight:600}
.tag{font-size:11px;padding:1px 7px;border-radius:6px;white-space:nowrap}.unused{background:#1f2937;color:#9ca3af}.active{background:rgba(38,166,154,.15);color:#26a69a}.expired,.revoked{background:rgba(239,83,80,.14);color:#ef5350}.cur{background:rgba(59,130,246,.16);color:#60a5fa}
.warn{color:#f0b90b}.mono{font-family:ui-monospace,Menlo,Consolas,monospace}
.card{background:#151a23;border:1px solid #232a36;border-radius:14px;padding:16px;margin-top:10px}
.qr{background:#fff;padding:10px;border-radius:10px;display:inline-block}
.mini{font-size:11.5px;color:#8b93a1}
.del{background:#151a23;border-color:#3a2530;color:#ef5350;padding:4px 9px;font-size:12px}
.act{background:#151a23;border-color:#2a3340;color:#e6e8ec;padding:4px 9px;font-size:12px;font-weight:500}
#mask{position:fixed;inset:0;background:rgba(0,0,0,.6);display:none;align-items:center;justify-content:center;z-index:9}
#mask .card{max-width:420px}
</style></head><body><div class="wrap">
<h1>看盘 · 授权管理</h1>
<div id="login" class="card"><div class="row"><input id="pass" type="password" placeholder="管理密码" style="flex:1"><button onclick="login()">进入</button></div><div class="mini" id="lmsg" style="margin-top:8px"></div></div>
<div id="panel" style="display:none">
  <h2>生成新密钥</h2>
  <div class="row"><select id="dur"><option value="7d">7 天</option><option value="1m" selected>1 个月</option><option value="3m">3 个月</option><option value="6m">6 个月</option><option value="1y">1 年</option><option value="perm">永久</option></select>
    <input id="label" placeholder="备注（可选，如 客户A）" style="flex:1"></div>
  <div class="row" style="margin-top:8px"><button style="flex:1;min-width:150px;padding:13px 11px" onclick="gen('pc',true)">生成电脑版发货包</button><button style="flex:1;min-width:150px;padding:13px 11px" onclick="gen('m',true)">生成手机版发货包</button></div>
  <div class="row" style="margin-top:8px"><button class="gh" style="font-size:12px;padding:5px 10px" onclick="gen('pc')">只生成电脑版密钥</button><button class="gh" style="font-size:12px;padding:5px 10px" onclick="gen('m')">只生成手机版密钥</button></div>
  <label class="mini" style="display:flex;gap:6px;align-items:center;margin-top:8px"><input type="checkbox" id="keyin" checked style="margin:0">把授权密钥也放进压缩包（取消勾选则单独发，更安全）</label>
  <div id="genOut"></div>

  <h2>应用版本（上传新版本后，用户下次打开自动更新；电脑版、手机版各保留最近 5 个版本，可一键回滚）</h2>
  <div class="card"><div class="mini" style="margin-bottom:8px;color:#e6e8ec;font-weight:600">电脑版</div><div class="row"><input id="file_pc" type="file" accept=".html,text/html" style="flex:1"><button id="upbtn_pc" onclick="upload('pc')">上传电脑版</button></div>
    <textarea id="notes_pc" rows="3" placeholder="更新说明（可选）：用户打开新版本时会弹窗显示，例如「新增盈亏日历；修复双币利息显示」。不填就不弹窗。" style="width:100%;margin-top:8px;box-sizing:border-box;resize:vertical;font:inherit;font-size:13px;padding:8px 10px;border-radius:8px;border:1px solid #2a2f3a;background:#0f1218;color:#e6e8ec"></textarea>
    <div class="mini" id="vinfo_pc" style="margin-top:10px"></div>
    <table id="vtbl_pc" style="margin-top:6px"><tbody></tbody></table></div>
  <div class="card"><div class="mini" style="margin-bottom:8px;color:#e6e8ec;font-weight:600">手机版 <span class="mini" style="font-weight:400;margin-left:8px">手机入口：<span class="mono" id="murl" style="user-select:all"></span>（用 Safari 打开后「添加到主屏幕」）</span></div><div class="row"><input id="file_m" type="file" accept=".html,text/html" style="flex:1"><button id="upbtn_m" onclick="upload('m')">上传手机版</button></div>
    <textarea id="notes_m" rows="3" placeholder="更新说明（可选）：手机版目前不弹窗，只记录在版本列表里。" style="width:100%;margin-top:8px;box-sizing:border-box;resize:vertical;font:inherit;font-size:13px;padding:8px 10px;border-radius:8px;border:1px solid #2a2f3a;background:#0f1218;color:#e6e8ec"></textarea>
    <div class="mini" id="vinfo_m" style="margin-top:10px"></div>
    <table id="vtbl_m" style="margin-top:6px"><tbody></tbody></table></div>

  <h2>密钥库 <button class="gh" onclick="dl()" style="font-size:12px;padding:5px 10px">下载用户加载器文件</button> <button class="gh" onclick="list()" style="font-size:12px;padding:5px 10px">刷新</button></h2>
  <div id="expireTip"></div>
  <table id="tbl"><thead><tr><th>密钥</th><th>类型</th><th>时长</th><th>状态</th><th>到期</th><th>设备</th><th>备注</th><th></th></tr></thead><tbody></tbody></table>
</div>
</div>
<div id="mask" onclick="if(event.target===this)this.style.display='none'"><div class="card" id="mbox"></div></div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/qrcodejs/1.0.0/qrcode.min.js"></script>
<script>
const SERVER='__ORIGIN__'; let PASS='';
const esc=s=>String(s==null?'':s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'})[c]);
async function api(action,body){const r=await fetch(SERVER+'/api/admin/'+action,{method:'POST',headers:{'content-type':'application/json','x-admin-pass':PASS},body:JSON.stringify(body||{})});return r.json();}
async function login(){PASS=document.getElementById('pass').value;const r=await api('list');if(r.ok){document.getElementById('login').style.display='none';document.getElementById('panel').style.display='block';render(r);}else document.getElementById('lmsg').textContent=r.err||'失败';}
function fmt(ts){return ts?new Date(ts).toLocaleString('zh-CN',{hour12:false}):'—';}
function qrCard(title,key,secret,otpauth,note){return '<div class="row" style="align-items:flex-start;gap:18px"><div style="text-align:center"><div class="qr" data-otp="'+esc(otpauth)+'"></div><div class="mini" style="margin-top:6px">① 谷歌验证器扫这个</div></div><div style="text-align:center"><div class="qr" data-otp="'+esc('WLKEY:'+key)+'"></div><div class="mini" style="margin-top:6px">② 手机登录页「扫码」扫这个<br>自动填入授权密钥</div></div><div style="flex:1;min-width:220px"><div class="mini">'+title+'</div><div class="mono" style="font-size:18px;margin:4px 0 12px;user-select:all">'+esc(key)+'</div><div class="mini">谷歌验证器：扫左侧二维码，或手动输入种子</div><div class="mono" style="font-size:12px;word-break:break-all;user-select:all;margin-top:4px">'+esc(secret)+'</div><div class="mini" style="margin-top:10px">'+note+'</div></div></div>';}
function drawQr(root){root.querySelectorAll('.qr[data-otp]').forEach(e=>{e.innerHTML='';new QRCode(e,{text:e.dataset.otp,width:150,height:150});});}
// ===== 一键发货包：密钥 + 谷歌验证二维码 + 使用说明（电脑版另带「看盘.html」），全部在你的浏览器里打包，不经过别的服务器 =====
function crc32(u){let t=crc32.t;if(!t){t=crc32.t=new Uint32Array(256);for(let n=0;n<256;n++){let c=n;for(let k=0;k<8;k++)c=c&1?0xEDB88320^(c>>>1):c>>>1;t[n]=c>>>0;}}let c=0xFFFFFFFF;for(let i=0;i<u.length;i++)c=t[(c^u[i])&255]^(c>>>8);return (c^0xFFFFFFFF)>>>0;}
function zipOf(files){const te=new TextEncoder(),parts=[],cen=[];let off=0;const d=new Date(),dt=((d.getFullYear()-1980)<<9)|((d.getMonth()+1)<<5)|d.getDate(),tm=(d.getHours()<<11)|(d.getMinutes()<<5)|(d.getSeconds()>>1);
  for(const f of files){const nm=te.encode(f.name),b=typeof f.data==='string'?te.encode(f.data):f.data,crc=crc32(b);
    const h=new DataView(new ArrayBuffer(30));h.setUint32(0,0x04034b50,true);h.setUint16(4,20,true);h.setUint16(6,0x0800,true);h.setUint16(10,tm,true);h.setUint16(12,dt,true);h.setUint32(14,crc,true);h.setUint32(18,b.length,true);h.setUint32(22,b.length,true);h.setUint16(26,nm.length,true);
    const c=new DataView(new ArrayBuffer(46));c.setUint32(0,0x02014b50,true);c.setUint16(4,20,true);c.setUint16(6,20,true);c.setUint16(8,0x0800,true);c.setUint16(12,tm,true);c.setUint16(14,dt,true);c.setUint32(16,crc,true);c.setUint32(20,b.length,true);c.setUint32(24,b.length,true);c.setUint16(28,nm.length,true);c.setUint32(42,off,true);
    parts.push(h.buffer,nm,b);cen.push(c.buffer,nm);off+=30+nm.length+b.length;}
  let cl=0;cen.forEach(x=>cl+=x.byteLength);const e=new DataView(new ArrayBuffer(22));e.setUint32(0,0x06054b50,true);e.setUint16(8,files.length,true);e.setUint16(10,files.length,true);e.setUint32(12,cl,true);e.setUint32(16,off,true);
  return new Blob(parts.concat(cen,[e.buffer]),{type:'application/zip'});}
// 二维码画成带标题的大图（480 见方 + 白边），微信里长按也能识别
function qrPng(text,title,sub){if(typeof QRCode==='undefined')throw new Error('二维码组件没有加载出来，请检查网络后刷新后台再试');const box=document.createElement('div');new QRCode(box,{text:text,width:480,height:480,correctLevel:QRCode.CorrectLevel.M});const q=box.querySelector('canvas');const c=document.createElement('canvas');c.width=600;c.height=700;const g=c.getContext('2d');g.fillStyle='#fff';g.fillRect(0,0,600,700);g.drawImage(q,60,60,480,480);g.fillStyle='#111';g.textAlign='center';g.font='600 30px system-ui,"PingFang SC","Microsoft YaHei",sans-serif';g.fillText(title,300,600);g.fillStyle='#666';g.font='22px system-ui,"PingFang SC","Microsoft YaHei",sans-serif';g.fillText(sub,300,642);return c.toDataURL('image/png');}
const b64u=d=>Uint8Array.from(atob(d.split(',')[1]),c=>c.charCodeAt(0));
function guideHtml(k,m,png,keyIn){const E=esc,li=a=>'<ol>'+a.map(x=>'<li>'+x+'</li>').join('')+'</ol>';
  const auth='<h2>第 1 步 · 手机装谷歌验证器</h2>'+li(['在应用商店搜索 <b>Google Authenticator</b>（谷歌身份验证器）并安装。','打开后点「+」→「扫描二维码」，扫下面这张。','加好后会显示 6 位数字，每 30 秒换一次，登录时要用。'])+'<div class="q"><img alt="谷歌验证器二维码" src="'+png+'"></div><p class="s">不方便扫码：点「+」→「输入设置密钥」，账号填「看盘」，密钥填：</p><div class="k sm">'+E(k.secret)+'</div>';
  const key=keyIn?'<div class="k">'+E(k.key)+'</div>':'<p class="w">授权密钥会单独发给你，不在这个包里。</p>';
  const use=m?'<h2>第 2 步 · 手机打开看盘</h2>'+li(['先连好 VPN。','苹果用 <b>Safari</b>、安卓用 <b>Chrome</b> 打开：<div class="k sm">'+E(SERVER)+'/m/</div>','把它添加到主屏幕：苹果点分享按钮 →「添加到主屏幕」；安卓点右上角菜单 →「添加到主屏幕」。','<b>从主屏幕的图标打开</b>，再填授权密钥和 6 位验证码。'])
    :'<h2>第 2 步 · 电脑打开看盘</h2>'+li(['先<b>解压</b>这个压缩包，不要在压缩包里直接双击。','把「看盘.html」放到一个固定的位置，比如桌面。<b>以后不要移动、改名</b>。','先连好 VPN，再用 <b>Edge</b> 或 <b>Chrome</b> 打开它（右键 → 打开方式）。以后一直用同一个浏览器。','填授权密钥和 6 位验证码，点「激活 / 登录」。第一次会下载程序，稍等几秒。']);
  return '<!DOCTYPE html><html lang="zh"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>看盘 · 使用说明</title><style>body{margin:0;background:#f5f6f8;color:#1b2230;font:16px/1.7 system-ui,"PingFang SC","Microsoft YaHei",sans-serif}main{max-width:640px;margin:0 auto;padding:28px 20px 48px}h1{font-size:24px;margin:0}h2{font-size:18px;margin:32px 0 8px}ol,ul{padding-left:22px;margin:8px 0}li{margin:6px 0}.s{color:#5b6472;font-size:14px;margin:8px 0}.k{font:600 20px/1.5 ui-monospace,Menlo,Consolas,monospace;background:#fff;border:1px solid #dfe3ea;border-radius:12px;padding:12px 16px;margin:8px 0;word-break:break-all;user-select:all;-webkit-user-select:all}.k.sm{font-size:15px;font-weight:500}.q{text-align:center;margin:12px 0}.q img{width:260px;border-radius:12px;border:1px solid #dfe3ea}.w{background:#fff4e0;border-radius:12px;padding:12px 16px;margin:12px 0}</style></head><body><main><h1>看盘 · 使用说明</h1><p class="s">'+(m?'手机版':'电脑版')+' · 有效期 '+E(k.durLabel)+(k.dur==='perm'?'':'（从第一次登录算起）')+'</p>'+auth+use+'<h2>你的授权密钥</h2>'+key+'<h2>以后使用</h2><ul><li>'+(m?'7 天':'72 小时')+'内打开不用再输验证码；超过后只需要再输一次 6 位数字。</li><li>程序会自动更新，不用重新安装。</li><li>必须联网，一般需要开着 VPN。</li></ul><h2>请注意</h2><ul><li><b>一个密钥只能用在一台设备</b>。换设备、换浏览器前，先联系发给你的人解绑。</li><li><b>记账数据只存在你自己的设备里</b>。清除浏览器数据、'+(m?'删除主屏幕图标':'移动或改名「看盘.html」')+'都可能让数据丢失，请定期在软件里导出备份。</li><li>接 Gate 时，API 只开<b>只读</b>权限，不要开交易和提币。</li><li>信号和回测只供参考，不是投资建议。</li><li>这个包里有你的登录凭证，不要转发给别人；登录成功后可以把压缩包删掉。</li></ul></main></body></html>';}
async function packFiles(k,keyIn){const m=k.ch==='m',png=qrPng(k.otpauth,'谷歌验证器扫这个','看盘 · 登录验证码');
  const files=[{name:'1-先看我-使用说明.html',data:guideHtml(k,m,png,keyIn)},{name:'2-谷歌验证器二维码.png',data:b64u(png)}];
  if(keyIn){files.push({name:'3-授权密钥.txt',data:'\uFEFF看盘 '+(m?'手机版':'电脑版')+' 授权密钥\r\n\r\n'+k.key+'\r\n\r\n有效期：'+k.durLabel+(k.dur==='perm'?'':'（从第一次登录算起）')+'\r\n'+(m?'打开网址：'+SERVER+'/m/\r\n':'')+'一个密钥只能用在一台设备，请不要转发。\r\n'});
    if(m)files.push({name:'4-登录页扫码填密钥.png',data:b64u(qrPng('WLKEY:'+k.key,'登录页点「扫码」扫这个','自动填入授权密钥'))});}
  if(!m){const r=await fetch(SERVER+'/loader');if(!r.ok)throw new Error('取不到「看盘.html」，请稍后再试');files.push({name:'看盘.html',data:await r.text()});}
  return files;}
function saveBlob(b,n){const a=document.createElement('a');a.href=URL.createObjectURL(b);a.download=n;document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),60000);}
async function pack(k,host){host.innerHTML='<div class="mini">正在打包…</div>';
  try{const ck=document.getElementById('keyin'),keyIn=!ck||ck.checked,name='看盘-'+(k.ch==='m'?'手机版':'电脑版')+'-'+(String(k.label||'').replace(/[^\u4e00-\u9fa5A-Za-z0-9._ -]/g,'').trim()||k.key.slice(0,4))+'.zip';
    const files=await packFiles(k,keyIn),blob=zipOf(files),file=new File([blob],name,{type:'application/zip'});
    let can=false;try{can=!!(navigator.canShare&&navigator.canShare({files:[file]}));}catch(e){}
    host.innerHTML='<div class="card" style="border-color:#24507f"><div><b>发货包好了</b>　<span class="mini">'+esc(name)+' · '+Math.max(1,Math.round(blob.size/1024))+' KB</span></div><div class="mini" style="margin:6px 0 10px">里面有：'+files.map(f=>esc(f.name)).join('、')+(keyIn?'<br><span class="warn">密钥和验证码二维码都在包里，拿到的人就能激活，请只私发给本人。</span>':'<br><span class="warn">密钥没有放进包里，记得单独发给对方。</span>')+'</div><div class="row"></div></div>';
    const row=host.querySelector('.row'),mk=(t,c,fn)=>{const b=document.createElement('button');b.className=c;b.textContent=t;b.onclick=fn;row.appendChild(b);};
    if(can)mk('发送给对方','',async()=>{try{await navigator.share({files:[file]});}catch(e){if(e.name!=='AbortError')saveBlob(blob,name);}});
    mk('保存压缩包',can?'gh':'',()=>saveBlob(blob,name));
    if(!keyIn)mk('复制密钥','gh',async()=>{try{await navigator.clipboard.writeText(k.key);}catch(e){prompt('长按复制密钥',k.key);}});
  }catch(e){host.innerHTML='<div class="card"><span class="warn">打包失败：'+esc(e.message)+'</span></div>';}}
function showPack(k){const b=document.getElementById('mbox');b.innerHTML='<div id="pkh"></div><div style="text-align:right;margin-top:12px"><button class="gh" onclick="document.getElementById(\'mask\').style.display=\'none\'">关闭</button></div>';document.getElementById('mask').style.display='flex';return pack(k,document.getElementById('pkh'));}
async function gen(ch,zip){const dur=document.getElementById('dur').value,label=document.getElementById('label').value;document.getElementById('genOut').innerHTML='<div class="card mini">正在生成…</div>';const r=await api('gen',{dur,label,ch});if(!r.ok){document.getElementById('genOut').innerHTML='';alert(r.err);return;}
  const o=document.getElementById('genOut');o.innerHTML='<div class="card">'+qrCard('授权密钥（发给用户）',r.key,r.secret,r.otpauth,(r.ch==='m'?'【手机版】':'【电脑版】')+'有效期 '+r.durLabel+'，用户首次输入密钥 + 验证码激活并绑定设备。'+(r.ch==='m'?'手机版每 7 天输一次验证码。':''))+'</div>';drawQr(o);if(zip){const h=document.createElement('div');o.insertBefore(h,o.firstChild);await pack({key:r.key,secret:r.secret,otpauth:r.otpauth,dur:r.dur,durLabel:r.durLabel,ch:r.ch,label},h);}list();}
function showQr(k){const b=document.getElementById('mbox');b.innerHTML=qrCard('授权密钥'+(k.label?'（'+esc(k.label)+'）':''),k.key,k.secret,k.otpauth,'用户换手机、验证器丢失时，让他重新扫这个二维码即可（密钥和设备绑定不变）。')+'<div style="text-align:right;margin-top:12px"><button class="gh" onclick="document.getElementById(\'mask\').style.display=\'none\'">关闭</button></div>';drawQr(b);document.getElementById('mask').style.display='flex';}
async function list(){const r=await api('list');if(r.ok)render(r);}
function renderVer(ch,m){
  const vt=document.querySelector('#vtbl_'+ch+' tbody'), vi=document.getElementById('vinfo_'+ch); vt.innerHTML='';
  if(!m){vi.innerHTML='<span class=warn>尚未上传'+(ch==='m'?'手机版':'电脑版')+'应用，'+(ch==='m'?'手机用户':'用户')+'登录后会打不开。</span>';return;}
  const cur=m.hist.find(h=>h.id===m.cur); vi.innerHTML='当前版本：<b>'+esc(cur?cur.label:'—')+'</b>'+(cur&&cur.len?'（'+(cur.len/1024|0)+' KB）':'')+'　·　上传或切换后约 1–2 分钟内生效';
  m.hist.forEach(h=>{const tr=document.createElement('tr');const isCur=h.id===m.cur;
    tr.innerHTML='<td>'+esc(h.label)+(h.notes?'<div class=mini style="white-space:pre-wrap;max-width:420px;margin-top:2px">'+esc(h.notes)+'</div>':'')+'</td><td class=mini>'+(h.len?(h.len/1024|0)+' KB':'')+'</td><td class=mini>'+fmt(h.at)+'</td><td>'+(isCur?'<span class="tag cur">当前</span>':'')+'</td><td></td>';
    if(!isCur){const b=document.createElement('button');b.className='act';b.textContent='回滚到这个版本';b.onclick=async()=>{if(confirm('所有'+(ch==='m'?'手机':'电脑')+'用户下次打开时将使用「'+h.label+'」，确定吗？')){const x=await api('setver',{id:h.id,ch});if(!x.ok)alert(x.err);list();}};tr.lastChild.appendChild(b);}
    vt.appendChild(tr);});
}
function render(r){
  renderVer('pc',r.meta); renderVer('m',r.metaM);
  const exp=r.keys.filter(k=>k.state==='expired');
  document.getElementById('expireTip').innerHTML = exp.length? '<div class="card" style="border-color:#3a2530"><span class=warn>⚠ 有 '+exp.length+' 个密钥已到期</span>，建议删除以保持库干净（到期密钥已自动拒绝登录）。</div>':'';
  const tb=document.querySelector('#tbl tbody');tb.innerHTML='';
  r.keys.forEach(k=>{const tr=document.createElement('tr');
    tr.innerHTML='<td class="mono" style="user-select:all">'+esc(k.key)+'</td><td class=mini>'+(k.ch==='m'?'手机':'电脑')+'</td><td>'+esc(k.durLabel)+'</td><td><span class="tag '+k.state+'">'+({unused:'未使用',active:'使用中',expired:'已到期',revoked:'已吊销'})[k.state]+'</span></td><td class=mini>'+(k.exp?fmt(k.exp):(k.dur==='perm'?'永久':'—'))+'</td><td class="mini mono">'+esc(k.device||'—')+'</td><td class=mini>'+esc(k.label||'')+'</td><td class=row></td>';
    const cell=tr.lastChild;
    const mk=(t,cls,fn)=>{const b=document.createElement('button');b.className=cls;b.textContent=t;b.onclick=fn;cell.appendChild(b);};
    if(k.state==='unused'||k.state==='active') mk('打包','act',()=>showPack(k));
    mk('二维码','act',()=>showQr(k));
    if(k.device) mk('解绑设备','act',async()=>{if(confirm('解绑后该密钥可在新设备重新激活'))await api('unbind',{key:k.key}).then(list);});
    mk(k.state==='revoked'?'恢复':'吊销','act',async()=>{await api('revoke',{key:k.key,on:k.state!=='revoked'}).then(list);});
    mk('删除','del',async()=>{if(confirm('删除后该用户下次联网即失效，不可恢复'))await api('del',{key:k.key}).then(list);});
    tb.appendChild(tr);});
}
async function upload(ch){const f=document.getElementById('file_'+ch).files[0];if(!f){alert('请选择 HTML 文件');return;}const btn=document.getElementById('upbtn_'+ch);const t0=btn.textContent;btn.disabled=true;btn.textContent='上传中…';
  try{const app=await f.text();const ver=f.name.replace(/\.html$/i,'');const ne=document.getElementById('notes_'+ch),notes=ne?ne.value:'';const r=await api('upload',{app,ver,ch,notes});if(r.ok){if(ne)ne.value='';alert('已上传'+(ch==='m'?'手机版':'电脑版')+'新版本，用户下次打开自动更新');list();}else alert(r.err);}
  finally{btn.disabled=false;btn.textContent=t0;}}
document.addEventListener('DOMContentLoaded',()=>{const e=document.getElementById('murl');if(e)e.textContent=SERVER+'/m/';});
function dlm(){fetch(SERVER+'/mloader').then(r=>r.text()).then(t=>{const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([t],{type:'text/html'}));a.download='index.html';a.click();});}
function dl(){fetch(SERVER+'/loader').then(r=>r.text()).then(t=>{const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([t],{type:'text/html'}));a.download='看盘.html';a.click();});}
document.getElementById('pass').addEventListener('keydown',e=>{if(e.key==='Enter')login();});
</script></body></html>`;

// 手机版入口（放到 Cloudflare Pages 当 index.html；后台「下载手机版入口 index.html」或访问 /mloader）。__SERVER__ 会替换成你的 Worker 网址。
// 打开流程（为速度优化）：7 天登录有效期内且本机有加密缓存 → 立即解密运行，同时后台校验授权、静默下载新版本（下次打开生效）；
// 被吊销 / 删除 / 到期 / 换绑 → 后台校验发现后立刻清掉缓存并回到登录页。超过 7 天 → 重新输一次谷歌验证码。
const MLOADER_HTML = String.raw`<!DOCTYPE html>
<html lang="zh-CN"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,user-scalable=no,viewport-fit=cover">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<meta name="apple-mobile-web-app-title" content="加密看盘">
<meta name="theme-color" content="#0f1115">
<meta name="format-detection" content="telephone=no">
<title>加密看盘</title>
<link rel="manifest" href="manifest.webmanifest">
<link rel="icon" href="icon-192.png">
<link rel="apple-touch-icon" href="apple-touch-icon.png">
<link rel="preconnect" href="__SERVER__" crossorigin>
<style>
:root{--bg:#0b0d12;--tx:#eceef2;--mu:#8b93a1;--ac:#6f97ff;--ac2:#8b7bff;--card:rgba(24,27,35,.62);--in:rgba(255,255,255,.05);--ln:rgba(255,255,255,.07);--lnf:rgba(111,151,255,.65);--dn:#ff6b6b;--up:#34c38f;--o1:#3d6dff;--o2:#8b5cf6;--o3:#13b5d8}
:root.light{--bg:#eef1f7;--tx:#0f172a;--mu:#64748b;--ac:#2f6bff;--ac2:#6d5cff;--card:rgba(255,255,255,.72);--in:rgba(15,23,42,.045);--ln:rgba(15,23,42,.08);--lnf:rgba(47,107,255,.6);--dn:#e5484d;--o1:#7aa2ff;--o2:#b9a7ff;--o3:#7ad7ee}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
html,body{margin:0;height:100%;background:var(--bg);color:var(--tx);font:15px/1.5 -apple-system,BlinkMacSystemFont,"SF Pro Text","PingFang SC","Helvetica Neue",sans-serif;-webkit-text-size-adjust:100%;overflow:hidden}
.amb{position:fixed;inset:-20%;pointer-events:none;filter:blur(70px);opacity:.55}
.amb i{position:absolute;border-radius:50%;animation:drift 18s ease-in-out infinite alternate;will-change:transform}
.amb{animation:ambin 1.6s cubic-bezier(.16,1,.3,1) both}
@keyframes ambin{from{opacity:0;transform:scale(1.15)}}
.amb i:nth-child(1){width:55vmax;height:55vmax;left:-10%;top:-12%;background:var(--o1)}
.amb i:nth-child(2){width:45vmax;height:45vmax;right:-12%;top:20%;background:var(--o2);animation-duration:22s}
.amb i:nth-child(3){width:40vmax;height:40vmax;left:15%;bottom:-18%;background:var(--o3);opacity:.6;animation-duration:26s}
:root.light .amb{opacity:.35}
@keyframes drift{to{transform:translate(4vmax,3vmax) scale(1.08)}}
.grain{position:fixed;inset:0;pointer-events:none;background:linear-gradient(180deg,transparent,color-mix(in srgb,var(--bg) 70%,transparent) 70%)}
#lg{position:fixed;inset:0;display:flex;flex-direction:column;justify-content:center;padding:calc(env(safe-area-inset-top) + 20px) 22px calc(env(safe-area-inset-bottom) + 20px);transition:opacity .5s cubic-bezier(.16,1,.3,1),transform .6s cubic-bezier(.16,1,.3,1),filter .5s}
#lg.out{opacity:0;transform:scale(1.06);filter:blur(12px)}
#boot{transition:opacity .45s cubic-bezier(.16,1,.3,1),transform .45s cubic-bezier(.16,1,.3,1)}
#boot.gone{opacity:0;transform:scale(.92)}
.hero{text-align:center;margin-bottom:22px}
.hero .logo{animation:pop2 1s cubic-bezier(.16,1,.3,1) both}
.hero h1{animation:rise .9s .08s cubic-bezier(.16,1,.3,1) both}
.hero .p{animation:rise .9s .14s cubic-bezier(.16,1,.3,1) both}
.logo{width:72px;height:72px;border-radius:18px;display:block;margin:0 auto 16px;box-shadow:0 14px 34px -10px color-mix(in srgb,var(--ac) 70%,transparent)}
h1{font-size:26px;line-height:1.2;margin:0;font-weight:700;letter-spacing:.3px}
.p{font-size:13.5px;color:var(--mu);margin:8px auto 0;line-height:1.6;max-width:300px}
.card{width:100%;max-width:400px;margin:0 auto;background:var(--card);-webkit-backdrop-filter:blur(28px) saturate(1.8);backdrop-filter:blur(28px) saturate(1.8);border-radius:28px;padding:20px 18px 18px;box-shadow:inset 0 0 0 1px var(--ln),0 24px 60px -24px rgba(0,0,0,.55);animation:rise 1s .2s cubic-bezier(.16,1,.3,1) both}
@keyframes rise{from{opacity:0;transform:translateY(26px) scale(.985);filter:blur(10px)}to{opacity:1;transform:none;filter:blur(0)}}
@keyframes pop2{0%{opacity:0;transform:scale(.6) translateY(10px);filter:blur(8px)}60%{opacity:1;transform:scale(1.04);filter:blur(0)}80%{transform:scale(.99)}100%{transform:none}}
.lb{display:flex;align-items:center;justify-content:space-between;font-size:12.5px;color:var(--mu);margin:0 4px 8px}
.lb b{font-weight:600;color:var(--tx);opacity:.85}
.fld{position:relative;display:flex;align-items:center;gap:10px;background:var(--in);border-radius:16px;padding:0 7px 0 14px;height:54px;box-shadow:inset 0 0 0 1px var(--ln);transition:box-shadow .35s cubic-bezier(.16,1,.3,1),background-color .35s,transform .45s cubic-bezier(.34,1.56,.64,1);margin-bottom:16px}
.fld.got{transform:scale(1.02);box-shadow:inset 0 0 0 1.5px var(--up)}
.fld:focus-within{box-shadow:inset 0 0 0 1.5px var(--lnf);background:color-mix(in srgb,var(--ac) 6%,var(--in))}
.fld svg{width:19px;height:19px;flex:none;color:var(--mu)}
.fld input{flex:1;min-width:0;height:100%;background:none;border:0;outline:none;color:var(--tx);font:600 15px/1 -apple-system,"SF Pro Text",sans-serif;font-variant-numeric:tabular-nums;letter-spacing:0;text-transform:uppercase}
.fld input::placeholder{color:var(--mu);opacity:.6;font-weight:400;letter-spacing:.5px}
.scb{flex:none;width:40px;height:40px;border:0;border-radius:12px;display:grid;place-items:center;background:color-mix(in srgb,var(--ac) 13%,transparent);color:var(--ac);transition:transform .35s cubic-bezier(.34,1.56,.64,1),background-color .25s}
.scb svg{width:20px;height:20px;color:var(--ac)}
.scb:active{transform:scale(.88)}
#scan{position:fixed;inset:0;z-index:20;background:#000;display:flex;flex-direction:column;opacity:0;pointer-events:none;transition:opacity .35s cubic-bezier(.16,1,.3,1)}
#scan.on{opacity:1;pointer-events:auto}
#scan video{position:absolute;inset:0;width:100%;height:100%;object-fit:cover}
.vf{position:absolute;left:50%;top:44%;width:min(68vw,280px);aspect-ratio:1;transform:translate(-50%,-50%) scale(.92);border-radius:28px;box-shadow:0 0 0 200vmax rgba(0,0,0,.55);transition:transform .5s cubic-bezier(.16,1,.3,1)}
#scan.on .vf{transform:translate(-50%,-50%) scale(1)}
.vf::before{content:"";position:absolute;inset:0;border-radius:inherit;border:2px solid rgba(255,255,255,.85);-webkit-mask:linear-gradient(#000 0 0) top left/34px 34px no-repeat,linear-gradient(#000 0 0) top right/34px 34px no-repeat,linear-gradient(#000 0 0) bottom left/34px 34px no-repeat,linear-gradient(#000 0 0) bottom right/34px 34px no-repeat}
.vf i{position:absolute;left:10%;right:10%;height:2px;border-radius:1px;background:linear-gradient(90deg,transparent,#6f97ff,transparent);box-shadow:0 0 14px #6f97ff;animation:sweep 2.2s cubic-bezier(.45,0,.55,1) infinite}
@keyframes sweep{0%{top:8%;opacity:0}15%{opacity:1}85%{opacity:1}100%{top:92%;opacity:0}}
.vf.hit::before{border-color:#34c38f}.vf.hit i{display:none}
.sct{position:absolute;left:0;right:0;top:calc(44% + min(34vw,140px) + 26px);text-align:center;color:#fff;font-size:14px;padding:0 30px;line-height:1.6;text-shadow:0 1px 6px rgba(0,0,0,.6)}
.sct small{display:block;color:rgba(255,255,255,.7);font-size:12px;margin-top:4px}
.scx{position:absolute;right:18px;top:calc(env(safe-area-inset-top) + 14px);width:42px;height:42px;border:0;border-radius:21px;background:rgba(40,40,46,.6);-webkit-backdrop-filter:blur(20px);backdrop-filter:blur(20px);color:#fff;display:grid;place-items:center}
.scx svg{width:20px;height:20px}
.scb2{position:absolute;left:50%;bottom:calc(env(safe-area-inset-bottom) + 34px);transform:translateX(-50%);height:46px;padding:0 20px;border:0;border-radius:23px;background:rgba(40,40,46,.6);-webkit-backdrop-filter:blur(20px);backdrop-filter:blur(20px);color:#fff;font-size:14px;font-weight:600;display:flex;align-items:center;gap:8px}
.scb2 svg{width:18px;height:18px}
.otp{position:relative;display:grid;grid-template-columns:repeat(6,1fr);gap:8px;margin-bottom:18px}
.otp i{height:58px;border-radius:14px;background:var(--in);box-shadow:inset 0 0 0 1px var(--ln);display:grid;place-items:center;font:600 24px/1 -apple-system,"SF Pro Display",sans-serif;font-style:normal;font-variant-numeric:tabular-nums;transition:box-shadow .35s cubic-bezier(.16,1,.3,1),background-color .35s,transform .45s cubic-bezier(.34,1.56,.64,1)}
.otp i.cur{transform:translateY(-2px)}
.otp i.f{background:color-mix(in srgb,var(--ac) 7%,var(--in))}
.otp i.f b{animation:pop .42s cubic-bezier(.34,1.56,.64,1)}
.otp i.cur{box-shadow:inset 0 0 0 1.5px var(--lnf)}
.otp i.cur::after{content:"";width:2px;height:24px;border-radius:1px;background:var(--ac);animation:blink 1s steps(1) infinite}
.otp i b{font-weight:600}
@keyframes pop{from{transform:translateY(8px) scale(.5);opacity:0;filter:blur(4px)}to{transform:none;opacity:1;filter:blur(0)}}
@keyframes blink{50%{opacity:0}}
#code{position:absolute;inset:0;width:100%;height:100%;opacity:0;border:0;background:none;color:transparent;caret-color:transparent;font-size:16px;z-index:2}
.ring{display:inline-flex;align-items:center;gap:6px;font-variant-numeric:tabular-nums}
.ring svg{width:16px;height:16px;transform:rotate(-90deg)}
.ring circle{fill:none;stroke-width:3}
.ring .bgc{stroke:var(--ln)}.ring .fgc{stroke:var(--ac);stroke-linecap:round;transition:stroke-dashoffset 1s linear,stroke .3s}
.ring.low .fgc{stroke:var(--dn)}
#go{position:relative;width:100%;height:54px;border:0;border-radius:16px;font-size:16.5px;font-weight:600;color:#fff;background:linear-gradient(135deg,var(--ac),var(--ac2));box-shadow:0 12px 28px -12px color-mix(in srgb,var(--ac) 80%,transparent);transition:transform .45s cubic-bezier(.34,1.56,.64,1),opacity .3s,filter .3s;overflow:hidden}
#go::after{content:"";position:absolute;inset:0;background:linear-gradient(105deg,transparent 35%,rgba(255,255,255,.28) 50%,transparent 65%);transform:translateX(-120%)}
#go.ld::after{animation:shine 1.3s cubic-bezier(.45,0,.55,1) infinite}
@keyframes shine{to{transform:translateX(120%)}}
#go:active{transform:scale(.96);transition-duration:.12s}
#go:disabled{filter:saturate(.7);opacity:.85}
#go .gsp{display:none;width:18px;height:18px;border:2.2px solid rgba(255,255,255,.9);border-top-color:transparent;border-radius:50%;animation:s .7s linear infinite;vertical-align:-3px;margin-right:8px}
#go.ld .gsp{display:inline-block}
.msg{font-size:13px;margin-top:12px;min-height:20px;text-align:center;line-height:1.5;transition:color .3s,opacity .3s,transform .4s cubic-bezier(.16,1,.3,1)}
.msg:empty{opacity:0;transform:translateY(-4px)}.msg.e{color:var(--dn)}.msg.k{color:var(--mu)}.msg.ok{color:var(--up)}
.shake{animation:shake .5s cubic-bezier(.36,.07,.19,.97)}
@keyframes shake{0%{transform:none}15%{transform:translateX(-9px)}30%{transform:translateX(7px)}45%{transform:translateX(-5px)}60%{transform:translateX(3px)}75%{transform:translateX(-1.5px)}100%{transform:none}}
.foot{text-align:center;font-size:11.5px;color:var(--mu);opacity:.75;margin-top:18px;line-height:1.6;animation:rise 1s .32s cubic-bezier(.16,1,.3,1) both}
.sp{display:inline-block;width:14px;height:14px;border:2px solid var(--ac);border-top-color:transparent;border-radius:50%;animation:s .7s linear infinite;vertical-align:-2px;margin-right:6px}@keyframes s{to{transform:rotate(360deg)}}
#boot{position:fixed;inset:0;display:flex;flex-direction:column;gap:14px;align-items:center;justify-content:center;color:var(--mu);font-size:13px}
#boot img{width:64px;height:64px;border-radius:16px;animation:breathe 1.6s ease-in-out infinite}
@keyframes breathe{50%{transform:scale(.94);opacity:.75}}
@media (max-height:640px){.hero{margin-bottom:14px}.logo{width:56px;height:56px;margin-bottom:10px}h1{font-size:22px}}
</style></head>
<body><div class="amb"><i></i><i></i><i></i></div><div class="grain"></div>
<div id="boot"><img src="apple-touch-icon.png" alt="" onerror="this.remove()"><span id="bootT"></span></div>
<div id="lg" hidden>
<div class="hero"><img class="logo" src="apple-touch-icon.png" alt="" onerror="this.remove()"><h1>欢迎回来</h1><p class="p" id="hint">输入授权密钥与谷歌验证器上的 6 位验证码，7 天内无需重复验证</p></div>
<div class="card"><div id="form">
<div class="lb"><b>授权密钥</b></div>
<label class="fld"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><circle cx="8" cy="15" r="4"/><path d="m10.8 12.2 8.7-8.7M16 7l3 3M14 9l2 2"/></svg><input id="key" placeholder="XXXX-XXXX-XXXX-XXXX" autocomplete="off" autocapitalize="characters" autocorrect="off" spellcheck="false"><button type="button" class="scb" id="scb" aria-label="扫码输入"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><path d="M4 8V6a2 2 0 0 1 2-2h2M16 4h2a2 2 0 0 1 2 2v2M20 16v2a2 2 0 0 1-2 2h-2M8 20H6a2 2 0 0 1-2-2v-2"/><path d="M7 12h10"/></svg></button></label>
<div class="lb"><b>谷歌验证码</b><span class="ring" id="ring"><svg viewBox="0 0 20 20"><circle class="bgc" cx="10" cy="10" r="8"/><circle class="fgc" cx="10" cy="10" r="8" stroke-dasharray="50.27" stroke-dashoffset="0"/></svg><span id="rs">30s</span></span></div>
<div class="otp" id="otp"><i></i><i></i><i></i><i></i><i></i><i></i><input id="code" inputmode="numeric" pattern="[0-9]*" maxlength="6" autocomplete="one-time-code" aria-label="6 位验证码"></div>
<button id="go"><span class="gsp"></span><span id="gol">登录</span></button>
<div class="msg" id="msg"></div></div></div>
<div id="scan"><video id="scv" playsinline muted autoplay></video><div class="vf" id="vf"><i></i></div><div class="sct" id="sct">把二维码放进框内<small>支持后台的「登录码」二维码；文字密钥可长按输入框选「扫描文本」</small></div><button class="scx" id="scx" aria-label="关闭"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"><path d="M6 6l12 12M18 6 6 18"/></svg></button><label class="scb2" for="scf"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="5" width="18" height="14" rx="3"/><circle cx="9" cy="10" r="2"/><path d="m21 16-5-5-8 8"/></svg>从相册识别</label><input type="file" id="scf" accept="image/*" style="position:fixed;left:-9999px;width:1px;height:1px;opacity:0"><canvas id="scc" hidden></canvas></div>
<div class="foot">密钥只在本机保存 · 与设备绑定<br>点密钥框右侧按钮可扫码输入</div>
</div>
<script>
(function(){
var STAGE='', SERVER='__SERVER__', CH='m', LS=localStorage, $=function(id){return document.getElementById(id);};
try{ if(LS.getItem('app-theme')==='light') document.documentElement.classList.add('light'); }catch(e){}
if('serviceWorker' in navigator && location.protocol==='https:') navigator.serviceWorker.register('sw.js').catch(function(){});
function devId(){var d=LS.getItem('wlm-dev');if(!d){d=(crypto.randomUUID?crypto.randomUUID():Date.now()+'-'+Math.random());LS.setItem('wlm-dev',d);}return d;}
function post(path,body){body=body||{};body.ch=CH;var ctl=('AbortController' in window)?new AbortController():null;var t=setTimeout(function(){ctl&&ctl.abort();},15000);
  return fetch(SERVER+path,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(body),signal:ctl?ctl.signal:undefined}).then(function(r){return r.text().then(function(t){try{return JSON.parse(t);}catch(e){throw new Error('服务器返回异常 HTTP '+r.status+' '+t.slice(0,60));}});}).finally(function(){clearTimeout(t);});}
var IDB={db:null,open:function(){var s=this;return s.db||(s.db=new Promise(function(ok,no){var r=indexedDB.open('wlm',1);r.onupgradeneeded=function(){r.result.createObjectStore('c');};r.onsuccess=function(){ok(r.result);};r.onerror=function(){no(r.error);};}));},
  get:function(k){return this.open().then(function(db){return new Promise(function(ok){var q=db.transaction('c').objectStore('c').get(k);q.onsuccess=function(){ok(q.result||null);};q.onerror=function(){ok(null);};});}).catch(function(){return null;});},
  put:function(k,v){return this.open().then(function(db){return new Promise(function(ok){var t=db.transaction('c','readwrite');t.objectStore('c').put(v,k);t.oncomplete=ok;t.onerror=ok;t.onabort=ok;});}).catch(function(){});},
  del:function(k){return this.open().then(function(db){return new Promise(function(ok){var t=db.transaction('c','readwrite');t.objectStore('c').delete(k);t.oncomplete=ok;t.onerror=ok;});}).catch(function(){});}};
function b64d(s){return Uint8Array.from(atob(s),function(c){return c.charCodeAt(0);});}
function aesKey(ck){return crypto.subtle.importKey('raw',b64d(ck),'AES-GCM',false,['encrypt','decrypt']);}
function saveApp(id,ck,app){var iv=crypto.getRandomValues(new Uint8Array(12));return aesKey(ck).then(function(k){return crypto.subtle.encrypt({name:'AES-GCM',iv:iv},k,new TextEncoder().encode(app));}).then(function(data){return IDB.put('app',{id:id,iv:iv,data:data});}).then(function(){LS.setItem('wlm-ck',ck);LS.setItem('wlm-ckid',id);}).catch(function(){});}
function cached(){var ck=LS.getItem('wlm-ck'),cid=LS.getItem('wlm-ckid');if(!ck)return Promise.resolve(null);
  return IDB.get('app').then(function(c){if(!c||c.id!==cid)return null;return aesKey(ck).then(function(k){return crypto.subtle.decrypt({name:'AES-GCM',iv:c.iv},k,c.data);}).then(function(b){return {id:c.id,app:new TextDecoder().decode(b)};});}).catch(function(){return null;});}
function fetchApp(r){var tk=r.tk;var p=tk?Promise.resolve(tk):post('/api/session',{token:LS.getItem('wlm-token'),device:devId(),have:''}).then(function(x){return x.tk;});
  return p.then(function(tk){return fetch(SERVER+'/api/app?tk='+encodeURIComponent(tk));}).then(function(res){if(!res.ok)throw new Error('下载失败 HTTP '+res.status);return res.text();}).then(function(app){return saveApp(r.id,r.ck,app).then(function(){return app;});});}
function run(app){document.open();document.write(app);document.close();}
function wipe(msg){['wlm-token','wlm-texp','wlm-ck','wlm-ckid'].forEach(function(k){LS.removeItem(k);});if(msg)LS.setItem('wlm-msg',msg);return IDB.del('app');}
function bg(have){return post('/api/session',{token:LS.getItem('wlm-token'),device:devId(),have:have}).then(function(r){
  if(r.ok){ if(r.need&&r.id) return fetchApp(r); return; }
  if(r.dead) return wipe(r.err).then(function(){location.reload();});
  if(r.need){ LS.removeItem('wlm-token'); LS.removeItem('wlm-texp'); }
}).catch(function(){});}
function showForm(h,err){var bt=$('boot');if(!bt.hidden){bt.classList.add('gone');setTimeout(function(){bt.hidden=true;},460);}$('lg').hidden=false;if(h)$('hint').textContent=h;var m=LS.getItem('wlm-msg');if(err||m){$('msg').className='msg e';$('msg').textContent=err||m;LS.removeItem('wlm-msg');}
  var sk=LS.getItem('wlm-key');if(sk){$('key').value=sk;setTimeout(function(){$('code').focus();},450);} paintOtp(); tick();}
function fmtKey(v){v=v.toUpperCase().replace(/[^A-Z0-9]/g,'').slice(0,16);return v.replace(/(.{4})(?=.)/g,'$1-');}
function paintOtp(){var v=$('code').value.replace(/\D/g,'').slice(0,6),c=$('otp').children,f=document.activeElement===$('code');for(var i=0;i<6;i++){var e=c[i],ch=v[i]||'';if(e._v!==ch){e._v=ch;e.innerHTML=ch?'<b>'+ch+'</b>':'';}e.className=(ch?'f':'')+(f&&i===Math.min(v.length,5)&&v.length<6?' cur':'');}}
function tick(){var s=30-Math.floor(Date.now()/1000)%30,r=$('ring');if(!r)return;$('rs').textContent=s+'s';r.querySelector('.fgc').setAttribute('stroke-dashoffset',(50.27*(1-s/30)).toFixed(2));r.classList.toggle('low',s<=5);}
setInterval(tick,1000);
function fail(t){var m=$('msg');m.className='msg e';m.textContent=t;var c=document.querySelector('.card');c.classList.remove('shake');void c.offsetWidth;c.classList.add('shake');$('go').disabled=false;$('go').classList.remove('ld');$('gol').textContent='登录';if(navigator.vibrate)navigator.vibrate(30);}
function bootMsg(t){var e=$('bootT');if(e)e.textContent=t;}
function boot(){
  var tok=LS.getItem('wlm-token'), texp=+(LS.getItem('wlm-texp')||0);
  if(tok && Date.now()<texp){
    return cached().then(function(c){
      if(c){ bg(c.id); run(c.app); return; }
      bootMsg('正在载入…');
      return post('/api/session',{token:tok,device:devId(),have:''}).then(function(r){
        if(r.ok){ if(!r.id){ showForm(null,'管理员尚未上传手机版程序'); return; } bootMsg('正在下载程序…'); return fetchApp(r).then(run); }
        if(r.dead) return wipe(r.err).then(function(){ showForm(null,r.err); });
        showForm('登录已满 7 天，请输入谷歌验证器上的 6 位数字');
      }).catch(function(){ showForm(null,'无法连接服务器，请检查网络后重试'); });
    });
  }
  showForm(tok?'登录已满 7 天，请输入谷歌验证器上的 6 位数字':null);
}
$('go').onclick=function(){
  var key=$('key').value.trim().toUpperCase(),code=$('code').value.replace(/\D/g,''),m=$('msg'),btn=$('go');
  if(key.replace(/-/g,'').length<16){fail('请填写完整的授权密钥');$('key').focus();return;} if(code.length!==6){fail('请输入 6 位验证码');$('code').focus();return;}
  btn.disabled=true;btn.classList.add('ld');$('gol').textContent='验证中';m.className='msg k';m.textContent='';STAGE='读取缓存';
  IDB.get('app').then(function(c){STAGE='连接授权服务器';return post('/api/auth',{key:key,device:devId(),code:code,have:c?c.id:''});}).then(function(r){STAGE='处理登录结果';
    if(!r.ok){fail(r.err||'登录失败');$('code').value='';paintOtp();return;}
    LS.setItem('wlm-token',r.token);LS.setItem('wlm-texp',r.texp||(Date.now()+6*864e5));LS.setItem('wlm-key',key);
    if(!r.id){fail('管理员尚未上传手机版程序');return;}
    $('gol').textContent='正在载入';m.className='msg ok';m.textContent='验证通过';STAGE='下载程序';
    var out=function(a){STAGE='启动程序';$('lg').classList.add('out');setTimeout(function(){run(a);},320);};
    var go=function(){return fetchApp(r).then(out);};
    if(!r.need){ LS.setItem('wlm-ck',r.ck); LS.setItem('wlm-ckid',r.id); return cached().then(function(c){ if(c&&c.id===r.id) out(c.app); else return go(); }); }
    return go();
  }).catch(function(e){fail('无法连接服务器（'+(STAGE||'')+'：'+((e&&e.message)||e||'网络错误')+'）');});
};
$('code').addEventListener('input',function(){ var v=this.value.replace(/\D/g,'').slice(0,6); if(this.value!==v)this.value=v; paintOtp(); if(v.length===6 && !$('go').disabled) setTimeout(function(){$('go').click();},120); });
['focus','blur'].forEach(function(t){$('code').addEventListener(t,paintOtp);});
$('key').addEventListener('input',function(){ var p=this.selectionStart,o=this.value,n=/WLKEY:/i.test(o)?(keyFrom(o)||fmtKey(o)):fmtKey(o); if(o!==n){ this.value=n; } if(n.length===19) $('code').focus(); });
function keyFrom(t){t=String(t||'').trim();var m=t.match(/WLKEY:([A-Z0-9-]{16,19})/i)||t.match(/\b([A-Z0-9]{4})-?([A-Z0-9]{4})-?([A-Z0-9]{4})-?([A-Z0-9]{4})\b/i);if(!m)return '';return fmtKey(m.length>2?m.slice(1,5).join(''):m[1]);}
var SC={on:false,st:null,raf:0,det:null};
function scanHit(txt){var k=keyFrom(txt);if(!k){ if(/^otpauth:/i.test(txt)){ $('sct').innerHTML='这是谷歌验证器的二维码<small>请扫后台的「② 登录码」二维码</small>'; } return false; }
  $('vf').classList.add('hit');if(navigator.vibrate)navigator.vibrate(20);setTimeout(function(){scanStop();var f=$('key');f.value=k;var fl=f.closest('.fld');fl.classList.add('got');setTimeout(function(){fl.classList.remove('got');},700);$('msg').className='msg ok';$('msg').textContent='已识别授权密钥';setTimeout(function(){$('code').focus();},380);},260);return true;}
function loadJsQR(){if(window.jsQR)return Promise.resolve(window.jsQR);if(loadJsQR.p)return loadJsQR.p;var urls=['https://cdn.jsdelivr.net/npm/jsqr@1.4.0/dist/jsQR.js','https://unpkg.com/jsqr@1.4.0/dist/jsQR.js','https://cdnjs.cloudflare.com/ajax/libs/jsQR/1.4.0/jsQR.min.js'];
  loadJsQR.p=new Promise(function(ok,no){var i=0;(function nx(){if(i>=urls.length){loadJsQR.p=null;no(new Error('识别组件加载失败'));return;}var sc=document.createElement('script');sc.src=urls[i++];sc.onload=function(){window.jsQR?ok(window.jsQR):nx();};sc.onerror=nx;document.head.appendChild(sc);})();});return loadJsQR.p;}
function decodeCanvas(cv){var g=cv.getContext('2d',{willReadFrequently:true}),d=g.getImageData(0,0,cv.width,cv.height),r=window.jsQR&&window.jsQR(d.data,cv.width,cv.height,{inversionAttempts:'attemptBoth'});return r?r.data:'';}
function scanLoop(){if(!SC.on)return;var v=$('scv');if(v.readyState>=2&&v.videoWidth){
  if(SC.det){SC.det.detect(v).then(function(rs){if(rs&&rs.length&&scanHit(rs[0].rawValue))return;SC.raf=requestAnimationFrame(scanLoop);}).catch(function(){SC.det=null;SC.raf=requestAnimationFrame(scanLoop);});return;}
  if(window.jsQR){var cv=$('scc'),w=Math.min(720,v.videoWidth),h=Math.round(v.videoHeight*w/v.videoWidth);cv.width=w;cv.height=h;cv.getContext('2d',{willReadFrequently:true}).drawImage(v,0,0,w,h);var t=decodeCanvas(cv);if(t&&scanHit(t))return;}}
  SC.raf=setTimeout(scanLoop,140);}
function scanStart(){$('vf').classList.remove('hit');$('sct').innerHTML='把二维码放进框内<small>支持后台的「登录码」二维码；文字密钥可长按输入框选「扫描文本」</small>';$('scan').classList.add('on');SC.on=true;
  if('BarcodeDetector' in window){try{SC.det=new BarcodeDetector({formats:['qr_code']});}catch(e){SC.det=null;}}
  if(!SC.det)loadJsQR().catch(function(e){$('sct').innerHTML='无法加载识别组件<small>请检查网络后重试，或手动输入密钥</small>';});
  if(!navigator.mediaDevices||!navigator.mediaDevices.getUserMedia){$('sct').innerHTML='此浏览器不支持调用相机<small>可点下方「从相册识别」</small>';return;}
  navigator.mediaDevices.getUserMedia({video:{facingMode:'environment',width:{ideal:1280},height:{ideal:720}},audio:false}).then(function(st){if(!SC.on){st.getTracks().forEach(function(t){t.stop();});return;}SC.st=st;var v=$('scv');v.srcObject=st;v.play().catch(function(){});scanLoop();})
  .catch(function(){$('sct').innerHTML='没有相机权限<small>请在设置里允许 Safari 使用相机，或点下方「从相册识别」</small>';});}
function scanStop(){SC.on=false;clearTimeout(SC.raf);cancelAnimationFrame(SC.raf);if(SC.st){SC.st.getTracks().forEach(function(t){t.stop();});SC.st=null;}$('scan').classList.remove('on');}
$('scb').onclick=function(e){e.preventDefault();scanStart();};
$('scx').onclick=scanStop;
$('scf').onchange=function(e){var f=e.target.files&&e.target.files[0];e.target.value='';if(!f)return;$('sct').innerHTML='正在识别图片…';var img=new Image();img.onload=function(){var go=function(){var cv=$('scc'),w=Math.min(1400,img.naturalWidth),h=Math.round(img.naturalHeight*w/img.naturalWidth);cv.width=w;cv.height=h;cv.getContext('2d',{willReadFrequently:true}).drawImage(img,0,0,w,h);
    var done=function(t){if(!(t&&scanHit(t)))$('sct').innerHTML='图片里没有识别到二维码<small>换一张清晰的截图再试</small>';};
    if(SC.det){SC.det.detect(cv).then(function(rs){done(rs&&rs[0]&&rs[0].rawValue);}).catch(function(){done(window.jsQR?decodeCanvas(cv):'');});}else done(decodeCanvas(cv));};
  if(SC.det||window.jsQR)go();else loadJsQR().then(go).catch(function(){$('sct').innerHTML='无法加载识别组件<small>请检查网络后重试</small>';});};img.src=URL.createObjectURL(f);};
boot();
})();
</script></body></html>`;

// ---------- 手机版入口（/m/）：登录页 + 图标 + 离线外壳，全部由本服务器提供，手机上只需更新 GitHub 与后台 ----------
const M_ICONS = {"apple-touch-icon.png": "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", "icon-192.png": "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", "icon-512.png": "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", "icon-maskable-512.png": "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"};
const M_MANIFEST = "{\n \"name\": \"\u52a0\u5bc6\u770b\u76d8\",\n \"short_name\": \"\u770b\u76d8\",\n \"id\": \"./\",\n \"start_url\": \"./\",\n \"scope\": \"./\",\n \"display\": \"standalone\",\n \"orientation\": \"any\",\n \"background_color\": \"#0f1115\",\n \"theme_color\": \"#0f1115\",\n \"lang\": \"zh-CN\",\n \"icons\": [\n  {\n   \"src\": \"icon-192.png\",\n   \"sizes\": \"192x192\",\n   \"type\": \"image/png\"\n  },\n  {\n   \"src\": \"icon-512.png\",\n   \"sizes\": \"512x512\",\n   \"type\": \"image/png\"\n  },\n  {\n   \"src\": \"icon-maskable-512.png\",\n   \"sizes\": \"512x512\",\n   \"type\": \"image/png\",\n   \"purpose\": \"maskable\"\n  }\n ]\n}";
const M_SW = "// \u624b\u673a\u7248\u5165\u53e3\u7684\u79bb\u7ebf\u5916\u58f3\uff08\u7531\u6388\u6743\u670d\u52a1\u5668\u5728 /m/ \u4e0b\u63d0\u4f9b\uff09\uff1a\u5165\u53e3\u9875\u4e0e\u56fe\u6807\u8d70\u7f13\u5b58\u79d2\u5f00\uff0c\u63a5\u53e3\u59cb\u7ec8\u8d70\u7f51\u7edc\nconst V = 'wl-m-__VER__';\nconst SHELL = ['./', 'manifest.webmanifest', 'icon-192.png', 'icon-512.png', 'apple-touch-icon.png'];\nconst clean = r => (r && r.redirected) ? r.blob().then(b => new Response(b, {status: 200, statusText: 'OK', headers: r.headers})) : Promise.resolve(r);\nself.addEventListener('install', e => { e.waitUntil(caches.open(V).then(c => Promise.all(SHELL.map(u => fetch(u, {cache: 'no-store'}).then(clean).then(r => r && r.ok ? c.put(u, r) : null).catch(() => null)))).then(() => self.skipWaiting())); });\nself.addEventListener('activate', e => { e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k !== V).map(k => caches.delete(k)))).then(() => self.clients.claim())); });\nself.addEventListener('fetch', e => {\n  const u = new URL(e.request.url);\n  if(e.request.method !== 'GET' || u.origin !== location.origin || !u.pathname.startsWith('/m/')) return;\n  if(e.request.mode === 'navigate'){\n    const net = fetch(e.request).then(clean).then(r => { if(r.ok){ const c = r.clone(); caches.open(V).then(x => x.put('./', c)); } return r; });\n    e.respondWith(caches.match('./').then(hit => hit ? clean(hit) : net).catch(() => net));\n    e.waitUntil(net.catch(() => {}));\n    return;\n  }\n  e.respondWith(caches.match(e.request).then(hit => hit ? clean(hit) : fetch(e.request).then(clean)));\n});\nself.addEventListener('notificationclick', e => {\n  e.notification.close(); const id = (e.notification.data || {}).id;\n  e.waitUntil(self.clients.matchAll({type: 'window', includeUncontrolled: true}).then(cs => { const c = cs[0]; if(c){ c.postMessage({type: 'open-news', id}); return c.focus(); } return self.clients.openWindow('./#news-' + (id || '')); }));\n});\n";
const M_VER = (() => { let h = 0; const t = M_SW + MLOADER_HTML.length; for(let i = 0; i < t.length; i++) h = (h * 31 + t.charCodeAt(i)) | 0; return (h >>> 0).toString(36); })();
function b64bytes(b){ const s = atob(b), u = new Uint8Array(s.length); for(let i = 0; i < s.length; i++) u[i] = s.charCodeAt(i); return u; }
function mobileRoute(p, url){
  if(p === '/m') return Response.redirect(url.origin + '/m/', 301);
  const H = (body, ct, cache) => new Response(body, {headers: {'content-type': ct, 'cache-control': cache || 'no-cache', 'x-content-type-options': 'nosniff'}});
  if(p === '/m/' || p === '/m/index.html') return H(MLOADER_HTML.replace(/__SERVER__/g, url.origin), 'text/html;charset=utf-8');
  if(p === '/m/sw.js') return new Response(M_SW.replace('__VER__', M_VER), {headers: {'content-type': 'application/javascript;charset=utf-8', 'cache-control': 'no-cache', 'service-worker-allowed': '/m/'}});
  if(p === '/m/manifest.webmanifest') return H(M_MANIFEST, 'application/manifest+json', 'public, max-age=3600');
  const ic = p.slice(3); if(M_ICONS[ic]) return H(b64bytes(M_ICONS[ic]), 'image/png', 'public, max-age=86400');
  return null;
}

// ======================= TradingView 行情（自选「TV」标签用）=======================
// 浏览器不能直接连 TradingView 的行情推送（需要 tradingview.com 的来源头），由本服务器代连：
//   /tv/q?s=TVC:GOLD,TVC:SILVER        → 最新价 / 涨跌 / 名称 / 小数位
//   /tv/k?s=TVC:GOLD&r=5&n=1000        → K 线（r：1 5 15 30 60 240 1D 1W）
//   /tv/f?q=xtiusd                     → 品种搜索
// 每次请求临时建一条连接，拿到数据即断开；同一 Worker 实例内做短时缓存，减少重复连接。
const TV_WS='https://data.tradingview.com/socket.io/websocket?from=chart%2F&type=chart';
const TV_UA='Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36';
const TV_FIELDS=['lp','ch','chp','description','local_description','short_name','exchange','original_name','pricescale','minmov','type','currency_code','lp_time','volume','high_price','low_price','open_price','prev_close_price','current_session','update_mode'];
const TV_RES={'1':1,'3':1,'5':1,'15':1,'30':1,'45':1,'60':1,'120':1,'180':1,'240':1,'480':1,'1D':1,'1W':1,'1M':1};
const TVC=new Map();
const tvCache=(k,ms,fn)=>{const h=TVC.get(k);if(h&&Date.now()-h.at<ms)return h.p;const p=fn();TVC.set(k,{at:Date.now(),p});p.catch(()=>TVC.delete(k));if(TVC.size>400)TVC.delete(TVC.keys().next().value);return p;};
const tvPack=o=>{const s=typeof o==='string'?o:JSON.stringify(o);return '~m~'+s.length+'~m~'+s;};
const tvSplit=d=>String(d).split(/~m~\d+~m~/).filter(Boolean);
const tvRid=p=>p+'_'+Math.random().toString(36).slice(2,14);
async function tvOpen(){
  if(globalThis.__TV_OPEN) return globalThis.__TV_OPEN();
  const r=await fetch(TV_WS,{headers:{Upgrade:'websocket',Origin:'https://www.tradingview.com','User-Agent':TV_UA}});
  const ws=r.webSocket; if(!ws) throw new Error('TradingView 连接失败（HTTP '+r.status+'）');
  ws.accept(); return ws;
}
// 建一条连接跑一个会话：onMsg(消息) 返回非 undefined 即结束；超时返回 onTimeout()
async function tvSession(start,onMsg,onTimeout,ms){
  const ws=await tvOpen();
  return new Promise((res,rej)=>{
    let done=false;const fin=(f,v)=>{if(done)return;done=true;clearTimeout(t);try{ws.close();}catch(e){}f(v);};
    const t=setTimeout(()=>{try{fin(res,onTimeout());}catch(e){fin(rej,e);}},ms||8000);
    const send=o=>{try{ws.send(tvPack(o));}catch(e){}};
    ws.addEventListener('message',ev=>{
      for(const body of tvSplit(typeof ev.data==='string'?ev.data:new TextDecoder().decode(ev.data))){
        if(body.startsWith('~h~')){try{ws.send(tvPack(body));}catch(e){}continue;}
        let m;try{m=JSON.parse(body);}catch(e){continue;}
        if(!m||!m.m)continue;
        if(m.m==='critical_error'||m.m==='protocol_error'){fin(rej,new Error('TradingView：'+JSON.stringify(m.p||'').slice(0,160)));return;}
        let v;try{v=onMsg(m);}catch(e){fin(rej,e);return;}
        if(v!==undefined){fin(res,v);return;}
      }
    });
    ws.addEventListener('close',()=>{try{fin(res,onTimeout());}catch(e){fin(rej,e);}});
    ws.addEventListener('error',()=>fin(rej,new Error('TradingView 连接中断')));
    send({m:'set_auth_token',p:['unauthorized_user_token']});
    start(send);
  });
}
const tvSym=s=>String(s||'').trim().toUpperCase().replace(/[^A-Z0-9:._!&\-]/g,'');
function tvQuote(v){
  if(!v)return null;
  return {lp:v.lp,ch:v.ch,chp:v.chp,d:v.local_description||v.description||'',de:v.description||'',sn:v.short_name||'',ex:v.exchange||'',ty:v.type||'',ps:v.pricescale||0,mm:v.minmov||1,cur:v.currency_code||'',t:v.lp_time||0,vol:v.volume,hi:v.high_price,lo:v.low_price,op:v.open_price,pc:v.prev_close_price,ss:v.current_session||'',um:v.update_mode||''};   // v362：update_mode（streaming=实时，delayed_streaming_900=延迟 15 分钟等）给数据源检测用
}
async function tvQuotes(list){
  const syms=[...new Set(list.map(tvSym).filter(Boolean))].slice(0,40); if(!syms.length) return {};
  const out={},acc={},fin=new Set(),qs=tvRid('qs');
  const ready=()=>syms.every(s=>fin.has(s));
  const build=()=>{syms.forEach(s=>{if(acc[s])out[s]=acc[s].err?{err:acc[s].err}:tvQuote(acc[s]);});return out;};
  return tvSession(send=>{
    send({m:'quote_create_session',p:[qs]});
    send({m:'quote_set_fields',p:[qs,...TV_FIELDS]});
    send({m:'quote_add_symbols',p:[qs,...syms]});
  },m=>{
    if(m.m==='qsd'){const d=m.p&&m.p[1];if(!d||!d.n)return;const k=d.n;
      if(d.s==='error'){acc[k]={err:(d.v&&d.v.error)||d.errmsg||'品种不存在'};fin.add(k);}
      else{acc[k]=Object.assign(acc[k]||{},d.v||{});}
      if(ready())return build();}
    if(m.m==='quote_completed'){const k=m.p&&m.p[1];if(k){fin.add(k);if(acc[k]&&acc[k].lp===undefined&&!acc[k].err)acc[k].err=acc[k].err||'暂无报价';}if(ready())return build();}
  },build,7000);
}
async function tvBars(sym,res,n){
  sym=tvSym(sym); if(!sym) throw new Error('缺少品种');
  if(!TV_RES[res]) throw new Error('不支持的周期 '+res);
  n=Math.max(2,Math.min(5000,n|0||300));
  const cs=tvRid('cs'),bars=new Map();let info=null;
  const pack=()=>({s:sym,info,b:[...bars.values()].sort((a,b)=>a[0]-b[0])});
  return tvSession(send=>{
    send({m:'chart_create_session',p:[cs,'']});
    send({m:'resolve_symbol',p:[cs,'sds_sym_1','='+JSON.stringify({symbol:sym,adjustment:'splits'})]});
    send({m:'create_series',p:[cs,'sds_1','s1','sds_sym_1',res,n,'']});
  },m=>{
    if(m.m==='symbol_error') throw new Error('品种不存在：'+sym);
    if(m.m==='series_error') throw new Error('K 线获取失败：'+JSON.stringify(m.p||'').slice(0,120));
    if(m.m==='symbol_resolved'){const x=m.p&&m.p[2]||{};info={d:x.local_description||x.description||'',de:x.description||'',ex:x.exchange||'',ty:x.type||'',ps:x.pricescale||0,mm:x.minmov||1,tz:x.timezone||'',cur:x.currency_code||'',sn:x.name||''};}
    if(m.m==='timescale_update'||m.m==='du'){const o=m.p&&m.p[1]&&m.p[1].sds_1;if(o&&Array.isArray(o.s))o.s.forEach(r=>{const v=r&&r.v;if(Array.isArray(v)&&v.length>=5)bars.set(v[0],[v[0],v[1],v[2],v[3],v[4],v[5]||0]);});}
    if(m.m==='series_completed')return pack();
  },()=>{if(bars.size)return pack();throw new Error('TradingView 超时没有返回 K 线');},9000);
}
async function tvFind(q){
  q=String(q||'').trim().slice(0,40); if(!q) return [];
  const u='https://symbol-search.tradingview.com/symbol_search/v3/?text='+encodeURIComponent(q)+'&hl=0&exchange=&lang=zh&search_type=undefined&domain=production&sort_by_country=US';
  const r=globalThis.__TV_SEARCH?await globalThis.__TV_SEARCH(u):await fetch(u,{headers:{Origin:'https://www.tradingview.com',Referer:'https://www.tradingview.com/','User-Agent':TV_UA}});
  if(!r.ok) throw new Error('TradingView 搜索失败（HTTP '+r.status+'）');
  const j=await r.json(),L=Array.isArray(j)?j:(j&&j.symbols)||[];
  const strip=s=>String(s||'').replace(/<\/?em>/g,'');
  return L.slice(0,30).map(x=>{const s=strip(x.symbol),ex=x.prefix||x.exchange||(x.source2&&x.source2.id)||'';return {id:(ex?ex+':':'')+s,s,ex:x.exchange||ex,d:strip(x.description),ty:x.type||'',cur:x.currency_code||''};});
}

// ======================= v362：国内期货（新浪期货）——TradingView 不提供上期所 / 大商所 / 广期所，改从新浪取 =======================
//   /cn/q?s=SHFE:AU1!,DCE:LH1!         → 报价，格式与 /tv/q 相同（lp ch chp t ss …）
//   /cn/k?s=SHFE:AU1!&r=5&n=300         → K 线，格式与 /tv/k 相同（b: [[t秒, o, h, l, c, v]]）
// 代码换算：交易所:品种1! → 新浪连续合约「品种0」（AU0 / LH0 / FG0 / LC0 …）。新浪接口要带 finance.sina.com.cn 的 Referer，浏览器带不了，所以经这里中转。
const SINA_H={Referer:'https://finance.sina.com.cn/',ua:'Mozilla/5.0'};
const cnCode=id=>{const m=String(id||'').toUpperCase().match(/^(?:[A-Z]+:)?([A-Z]{1,3})(?:1!|0)?$/);return m?m[1]+'0':'';};
const CN_PS={AU:100,AG:1,LH:1,JM:10,FG:1,SA:1,LC:1,PS:1,CU:1,AL:1,ZN:1,RB:1,I:10,SC:10,M:1,Y:1,P:1,TA:1,MA:1,SR:1,CF:1};   // 价格小数位（100 = 两位）
const bjT=(d,t)=>Date.parse(d+'T'+t+'+08:00');
async function sinaText(u){const r=await fetch(u,{headers:{Referer:SINA_H.Referer,'User-Agent':TV_UA}});if(!r.ok)throw new Error('新浪行情返回 HTTP '+r.status);return new TextDecoder('utf-8',{fatal:false}).decode(await r.arrayBuffer());}
async function cnQuotes(ids){
  const map={};ids.forEach(id=>{const c=cnCode(id);if(c)(map[c]=map[c]||[]).push(id);});
  const codes=Object.keys(map);if(!codes.length)return {};
  const txt=await sinaText('https://hq.sinajs.cn/list='+codes.map(c=>'nf_'+c).join(','));
  const out={},now=Date.now();
  txt.split(/;\s*\n?/).forEach(line=>{
    const m=line.match(/hq_str_nf_([A-Z]+0)="([^"]*)"/);if(!m||!map[m[1]])return;
    const f=m[2].split(','),ids2=map[m[1]];
    if(f.length<15||!(+f[8]>0)){ids2.forEach(id=>out[id]={err:'新浪暂无该品种行情'});return;}
    const hms=String(f[1]||'').padStart(6,'0'),date=/^\d{4}-\d{2}-\d{2}$/.test(f[17]||'')?f[17]:new Date(now+8*3600e3).toISOString().slice(0,10);
    let t=bjT(date,hms.slice(0,2)+':'+hms.slice(2,4)+':'+hms.slice(4,6));if(!isFinite(t)||t>now+3600e3)t=now;
    const lp=+f[8],pre=+f[10]>0?+f[10]:+f[5]>0?+f[5]:lp,ch=lp-pre;
    const q={lp,ch:+ch.toFixed(6),chp:pre?+(ch/pre*100).toFixed(4):0,d:'',de:'',sn:m[1].replace(/0$/,''),ex:'',ty:'futures',ps:CN_PS[m[1].replace(/0$/,'')]||1,mm:1,cur:'CNY',t:Math.floor(t/1000),vol:+f[14]||0,hi:+f[3]||lp,lo:+f[4]||lp,op:+f[2]||lp,pc:pre,oi:+f[13]||0,ss:now-t<180e3?'market':'out_of_session',um:'streaming'};
    ids2.forEach(id=>{out[id]=Object.assign({},q,{ex:String(id).split(':')[0]});});
  });
  ids.forEach(id=>{if(!out[id])out[id]={err:cnCode(id)?'新浪暂无该品种行情':'代码无法识别'};});
  return out;
}
// 新浪 K 线：分钟线 getFewMinLine（type=1/5/15/30/60，时间是这根的结束时间）、日线 getDailyKLine；其它周期由这些合成
function sinaArr(txt){const a=txt.indexOf('['),b=txt.lastIndexOf(']');if(a<0||b<a)return [];try{return JSON.parse(txt.slice(a,b+1));}catch(e){return [];}}
async function sinaMin(code,type){
  const L=sinaArr(await sinaText('https://stock2.finance.sina.com.cn/futures/api/jsonp.php/var%20_'+code+'=/InnerFuturesNewService.getFewMinLine?symbol='+code+'&type='+type));
  return L.map(x=>{const t=Date.parse(String(x.d).replace(' ','T')+'+08:00')/1000-type*60;return [t,+x.o,+x.h,+x.l,+x.c,+x.v||0];}).filter(b=>isFinite(b[0])&&b[4]>0);
}
async function sinaDay(code){
  const L=sinaArr(await sinaText('https://stock2.finance.sina.com.cn/futures/api/jsonp.php/var%20_'+code+'=/InnerFuturesNewService.getDailyKLine?symbol='+code));
  return L.map(x=>[Date.parse(String(x.d).slice(0,10)+'T00:00:00+08:00')/1000,+x.o,+x.h,+x.l,+x.c,+x.v||0]).filter(b=>isFinite(b[0])&&b[4]>0);
}
function aggBars(B,key){const out=[];let cur=null,k0=null;B.forEach(b=>{const k=key(b[0]);if(k!==k0){if(cur)out.push(cur);cur=[k,b[1],b[2],b[3],b[4],b[5]];k0=k;}else{cur[2]=Math.max(cur[2],b[2]);cur[3]=Math.min(cur[3],b[3]);cur[4]=b[4];cur[5]+=b[5];}});if(cur)out.push(cur);return out;}
async function cnBars(id,r,n){
  const code=cnCode(id);if(!code)throw new Error('代码无法识别：'+id);
  const BJ=8*3600,bucket=sec=>t=>Math.floor((t+BJ)/sec)*sec-BJ;
  let b;
  if(r==='1'){b=await sinaMin(code,1);if(!b.length)b=await sinaMin(code,5);}
  else if(r==='3')b=aggBars(await sinaMin(code,1),bucket(180));
  else if(['5','15','30','60'].includes(r))b=await sinaMin(code,+r);
  else if(r==='45')b=aggBars(await sinaMin(code,15),bucket(2700));
  else if(['120','180','240','480'].includes(r))b=aggBars(await sinaMin(code,60),bucket(+r*60));
  else if(r==='1D')b=await sinaDay(code);
  else if(r==='1W')b=aggBars(await sinaDay(code),t=>{const d=new Date((t+BJ)*1000),wd=(d.getUTCDay()+6)%7;return t-wd*86400;});
  else if(r==='1M')b=aggBars(await sinaDay(code),t=>{const d=new Date((t+BJ)*1000);return Date.UTC(d.getUTCFullYear(),d.getUTCMonth(),1)/1000-BJ;});
  else throw new Error('不支持的周期：'+r);
  if(!b.length)throw new Error('新浪暂无 '+code+' 的 K 线');
  return {s:id,info:{sn:code.replace(/0$/,''),ex:String(id).split(':')[0],ty:'futures',cur:'CNY',ps:CN_PS[code.replace(/0$/,'')]||1},b:b.slice(-Math.max(2,Math.min(5000,n||300)))};
}
async function tvRoute(p,url){
  const J=(o,st)=>new Response(JSON.stringify(o),{status:st||200,headers:{'content-type':'application/json;charset=utf-8','access-control-allow-origin':'*','cache-control':'no-store'}});
  try{
    if(p==='/tv/q'){const L=(url.searchParams.get('s')||'').split(',').map(tvSym).filter(Boolean).sort();return J({ok:1,d:await tvCache('q|'+L.join(','),1500,()=>tvQuotes(L))});}
    if(p==='/tv/k'){const s=tvSym(url.searchParams.get('s')),r=url.searchParams.get('r')||'60',n=+url.searchParams.get('n')||300;return J(Object.assign({ok:1},await tvCache('k|'+s+'|'+r+'|'+n,n<=5?2500:15000,()=>tvBars(s,r,n))));}
    if(p==='/cn/q'){const L=(url.searchParams.get('s')||'').split(',').map(x=>x.trim()).filter(Boolean).slice(0,40).sort();return J({ok:1,src:'sina',d:await tvCache('cq|'+L.join(','),1500,()=>cnQuotes(L))});}
    if(p==='/cn/k'){const s=String(url.searchParams.get('s')||'').trim(),r=url.searchParams.get('r')||'60',n=+url.searchParams.get('n')||300;return J(Object.assign({ok:1,src:'sina'},await tvCache('ck|'+s+'|'+r+'|'+n,n<=5?2500:15000,()=>cnBars(s,r,n))));}
    if(p==='/tv/f')return J({ok:1,r:await tvCache('f|'+(url.searchParams.get('q')||'').toLowerCase(),600000,()=>tvFind(url.searchParams.get('q')))});
    return J({ok:0,err:'not found'},404);
  }catch(e){return J({ok:0,err:String(e&&e.message||e)},502);}
}

// ======================= Gate 私有接口转发（自动记账用，只读）=======================
// 浏览器在本机用 Secret 算好签名，这里只把 KEY / SIGN / Timestamp 原样转给 Gate（拿不到 Secret，也无法改动请求内容）
// 只允许下列 GET 查询接口；不存储、不记录任何请求内容
// ===== 研报 B 档数据（v385）：ETF 资金流（Farside 公开表格）、CFTC 持仓报告（官方 SODA 接口）、国内期货仓单（东方财富数据中心）。只读公开数据，按时缓存 =====
const FD_UA='Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0 Safari/537.36';
async function fdCached(key,ttl,fn){
  const c=caches.default, ck=new Request('https://fd.cache/'+encodeURIComponent(key));
  try{ const h=await c.match(ck); if(h) return await h.json(); }catch(e){}
  const v=await fn(); try{ await c.put(ck,new Response(JSON.stringify(v),{headers:{'content-type':'application/json','cache-control':'max-age='+ttl}})); }catch(e){}
  return v;
}
const MON={Jan:1,Feb:2,Mar:3,Apr:4,May:5,Jun:6,Jul:7,Aug:8,Sep:9,Oct:10,Nov:11,Dec:12};
async function fdEtf(a){
  if(!/^(btc|eth|sol)$/.test(a)) throw new Error('不支持的资产');
  const r=await fetch('https://farside.co.uk/'+a+'/',{headers:{'user-agent':FD_UA,'accept':'text/html'}}); if(!r.ok) throw new Error('Farside 返回 '+r.status);
  const html=await r.text(), rows=[];
  const trs=html.split(/<tr[\s>]/i).slice(1);
  for(const tr of trs){
    const cells=[...tr.matchAll(/<t[dh][^>]*>([\s\S]*?)<\/t[dh]>/gi)].map(m=>m[1].replace(/<[^>]+>/g,'').replace(/&nbsp;/g,' ').trim());
    if(cells.length<3) continue; const m=cells[0].match(/^(\d{1,2}) ([A-Z][a-z]{2}) (\d{4})$/); if(!m||!MON[m[2]]) continue;
    const fund=cells.slice(1,-1), dash=fund.filter(x=>x==='-'||x==='').length;   // 当天还没公布：多数基金是「-」
    const t=cells[cells.length-1], neg=/^\(.*\)$/.test(t), v=parseFloat(t.replace(/[(),]/g,''));
    if(fund.length&&dash>fund.length/2){ continue; }
    rows.push({d:m[3]+'-'+String(MON[m[2]]).padStart(2,'0')+'-'+m[1].padStart(2,'0'),t:isFinite(v)?(neg?-v:v):null});
  }
  if(!rows.length) throw new Error('没有解析到数据（页面格式可能变了）');
  return {a,src:'Farside Investors',unit:'百万美元',rows:rows.slice(-400)};
}
const COT_OK=/^[0-9A-Z]{6}$/;
async function fdCot(codes){
  const out={};
  for(const c of codes){ if(!COT_OK.test(c)) continue;
    const u='https://publicreporting.cftc.gov/resource/6dca-aqww.json?$select='+encodeURIComponent('report_date_as_yyyy_mm_dd,open_interest_all,noncomm_positions_long_all,noncomm_positions_short_all,comm_positions_long_all,comm_positions_short_all,market_and_exchange_names')+'&$where='+encodeURIComponent("cftc_contract_market_code='"+c+"'")+'&$order='+encodeURIComponent('report_date_as_yyyy_mm_dd DESC')+'&$limit=160';
    try{ const r=await fetch(u,{headers:{'accept':'application/json','user-agent':FD_UA}}); if(!r.ok){ out[c]={err:'CFTC 返回 '+r.status}; continue; }
      const j=await r.json(); out[c]={name:j[0]&&j[0].market_and_exchange_names||'',rows:j.map(x=>({d:String(x.report_date_as_yyyy_mm_dd||'').slice(0,10),oi:+x.open_interest_all,nl:+x.noncomm_positions_long_all,ns:+x.noncomm_positions_short_all,cl:+x.comm_positions_long_all,cs:+x.comm_positions_short_all})).reverse()}; }
    catch(e){ out[c]={err:e.message}; } }
  return out;
}
const EM='https://datacenter-web.eastmoney.com/api/data/v1/get?';
async function fdInv(names){
  const list=await fdCached('em-codes',86400,async()=>{ const r=await fetch(EM+new URLSearchParams({reportName:'RPT_FUTU_POSITIONCODE',columns:'TRADE_MARKET_CODE,TRADE_CODE,TRADE_TYPE',filter:'(IS_MAINCODE="1")',pageNumber:'1',pageSize:'500',source:'WEB',client:'WEB'}),{headers:{'user-agent':FD_UA,'referer':'https://data.eastmoney.com/'}}); const j=await r.json(); return (j&&j.result&&j.result.data||[]).map(x=>({c:x.TRADE_CODE,n:x.TRADE_TYPE,m:x.TRADE_MARKET_CODE})); });
  const out={};
  for(const raw of names){ const alts=raw.split('|').filter(Boolean); const hit=list.find(x=>alts.some(a=>x.n===a))||list.find(x=>alts.some(a=>x.n&&x.n.includes(a)));
    if(!hit){ out[raw]={err:'没有这个品种的仓单数据'}; continue; }
    try{ const r=await fetch(EM+new URLSearchParams({reportName:'RPT_FUTU_STOCKDATA',columns:'SECURITY_CODE,TRADE_DATE,ON_WARRANT_NUM,ADDCHANGE',filter:'(SECURITY_CODE="'+hit.c+'")',pageNumber:'1',pageSize:'250',sortTypes:'-1',sortColumns:'TRADE_DATE',source:'WEB',client:'WEB'}),{headers:{'user-agent':FD_UA,'referer':'https://data.eastmoney.com/'}});
      const j=await r.json(), d=(j&&j.result&&j.result.data||[]).map(x=>({d:String(x.TRADE_DATE).slice(0,10),v:+x.ON_WARRANT_NUM,ch:+x.ADDCHANGE})).reverse();
      out[raw]=d.length?{name:hit.n,rows:d}:{err:'暂无仓单数据'}; }catch(e){ out[raw]={err:e.message}; } }
  return out;
}
async function fdRoute(p,url){
  const H={'access-control-allow-origin':'*','content-type':'application/json;charset=utf-8','cache-control':'no-store'}, R=(o,s)=>new Response(JSON.stringify(o),{status:s||200,headers:H});
  try{
    if(p==='/fd/etf'){ const a=(url.searchParams.get('a')||'btc').toLowerCase(); return R(Object.assign({ok:1},await fdCached('etf-'+a,1800,()=>fdEtf(a)))); }
    if(p==='/fd/cot'){ const cs=(url.searchParams.get('c')||'').toUpperCase().split(',').filter(Boolean).slice(0,8).sort(); return R({ok:1,d:await fdCached('cot-'+cs.join(','),21600,()=>fdCot(cs))}); }
    if(p==='/fd/inv'){ const ns=(url.searchParams.get('n')||'').split(',').map(s=>s.trim()).filter(Boolean).slice(0,12); return R({ok:1,d:await fdCached('inv-'+ns.join(','),3600,()=>fdInv(ns))}); }
    return R({ok:0,err:'not found'},404);
  }catch(e){ return R({ok:0,err:e.message},502); }
}
// ===== 研报分享链接（v402）：已授权的 App 上传一份 PDF，存 24 小时，换一个短链接；打开链接直接看 PDF =====
async function rsRoute(req, env, p, url){
  const CH = {'access-control-allow-origin':'*','access-control-allow-methods':'GET,POST,OPTIONS','access-control-allow-headers':'content-type,x-wl-tk,x-name','access-control-max-age':'86400'};
  const JR = (o, c) => new Response(JSON.stringify(o), {status: c || 200, headers: Object.assign({'content-type':'application/json;charset=utf-8','cache-control':'no-store'}, CH)});
  if(req.method === 'OPTIONS') return new Response(null, {headers: CH});
  if(p === '/rs' && req.method === 'POST'){
    const t = await verifyToken(req.headers.get('x-wl-tk'), env.TOKEN_SECRET); if(!t || !t.key) return JR({ok:0, err:'需要在已授权的 App 里使用'}, 401);
    const w = rlHit('rs:'+t.key, 40, 3600e3) || rlHit('rsip:'+ipOf(req), 60, 3600e3); if(w) return JR({ok:0, err:'分享太频繁，请稍后再试'}, 429);
    const buf = await req.arrayBuffer(); if(buf.byteLength < 100 || buf.byteLength > 8 * 1048576) return JR({ok:0, err:'文件大小不对（最大 8 MB）'}, 413);
    const head = new Uint8Array(buf, 0, 5); if(String.fromCharCode(...head) !== '%PDF-') return JR({ok:0, err:'只能分享 PDF'}, 415);
    const abc = 'abcdefghijkmnpqrstuvwxyzABCDEFGHJKLMNPQRSTUVWXYZ23456789', rnd = crypto.getRandomValues(new Uint8Array(12)); let id = ''; for(const b of rnd) id += abc[b % abc.length];
    let name = ''; try{ name = decodeURIComponent(req.headers.get('x-name') || '').replace(/[\\/:*?"<>|\r\n]+/g, '-').slice(0, 80); }catch(e){}
    await env.LIC.put('rs:'+id, buf, {expirationTtl: 86400, metadata: {n: name || '研报.pdf', at: Date.now()}});
    return JR({ok:1, url: url.origin + '/rs/' + id, exp: Date.now() + 86400e3});
  }
  const id = p.slice(4); if(!/^[A-Za-z0-9]{12}$/.test(id)) return new Response('Not found', {status: 404});
  const r = await env.LIC.getWithMetadata('rs:'+id, {type: 'arrayBuffer'});
  if(!r || !r.value) return new Response('<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><body style="font:16px -apple-system,sans-serif;display:grid;place-items:center;height:90vh;color:#555;margin:0"><div>这个研报链接已过期（有效期 24 小时）</div></body>', {status: 404, headers: {'content-type':'text/html;charset=utf-8'}});
  const n = (r.metadata && r.metadata.n) || '研报.pdf';
  return new Response(r.value, {headers: {'content-type':'application/pdf','content-disposition':"inline; filename=\"report.pdf\"; filename*=UTF-8''"+encodeURIComponent(n),'cache-control':'private, max-age=3600','x-robots-tag':'noindex'}});
}
// 研报 AI 撰写转发：只允许下列服务商；请求体限 300 KB；不记录、不保存 Key
const AI_HOST={zhipu:'https://open.bigmodel.cn/api/paas/v4/chat/completions',deepseek:'https://api.deepseek.com/chat/completions',qwen:'https://dashscope.aliyuncs.com/compatible-mode/v1/chat/completions',moonshot:'https://api.moonshot.cn/v1/chat/completions',openai:'https://api.openai.com/v1/chat/completions',claude:'https://api.anthropic.com/v1/messages'};
async function aiRelay(req, env){
  const H={'access-control-allow-origin':'*','content-type':'application/json;charset=utf-8','cache-control':'no-store'}, E=(m,c)=>new Response(JSON.stringify({err:m}),{status:c,headers:H});
  const txt=await req.text(); if(txt.length>300000) return E('请求太大',413);
  let b; try{ b=JSON.parse(txt); }catch(e){ return E('请求格式错误',400); }
  // Cloudflare Workers AI 已停用（v381）：避免其他用户共用本账号的免费额度
  if(b&&b.prov==='cf') return E('Cloudflare Workers AI 已停用，请在 AI 撰写设置里改用 DeepSeek 或智谱',410);
  const u=AI_HOST[b&&b.prov]; if(!u) return E('不支持的服务商',400); if(!b.key||typeof b.key!=='string'||!b.body||typeof b.body!=='object') return E('缺少 Key 或请求内容',400);
  const h=b.prov==='claude'?{'content-type':'application/json','x-api-key':b.key,'anthropic-version':'2023-06-01'}:{'content-type':'application/json','authorization':'Bearer '+b.key};
  let r; try{ r=await fetch(u,{method:'POST',headers:h,body:JSON.stringify(b.body)}); }catch(e){ return E('连接服务商失败：'+e.message,502); }
  return new Response(r.body,{status:r.status,headers:H});
}
const GATE_OK=new Set(['/api/v4/spot/accounts','/api/v4/spot/my_trades','/api/v4/spot/orders','/api/v4/earn/dual/orders','/api/v4/earn/dual/investment_plan','/api/v4/earn/uni/lends','/api/v4/unified/accounts','/api/v4/futures/usdt/positions','/api/v4/futures/usdt/position_close','/api/v4/futures/usdt/orders','/api/v4/futures/usdt/price_orders','/api/v4/spot/open_orders','/api/v4/spot/price_orders','/api/v4/spot/account_book','/api/v4/options/my_trades','/api/v4/options/my_settlements','/api/v4/options/positions','/api/v4/options/position_close','/api/v4/options/accounts','/api/v4/options/account_book','/api/v4/wallet/deposits','/api/v4/wallet/withdrawals','/api/v4/wallet/total_balance','/api/v4/account/detail']);
async function gateRelay(req, env){
  const H={'content-type':'application/json;charset=utf-8','access-control-allow-origin':'*','cache-control':'no-store','x-now':String(Date.now()),'access-control-expose-headers':'x-now'};
  if(req.method!=='POST') return new Response(JSON.stringify({err:'method'}),{status:405,headers:H});
  let b; try{ b=JSON.parse(await req.text()); }catch(e){ return new Response(JSON.stringify({err:'bad body'}),{status:400,headers:H}); }
  const p=String(b.p||''), q=String(b.q||'');
  // 访问次数限制：带授权令牌的（新版软件）每个授权每分钟 240 次；不带令牌的（旧版或陌生人）每个 IP 每分钟 120 次
  { let who = null; if(b.tk && env){ const t = await verifyToken(b.tk, env.TOKEN_SECRET); if(t) who = 'g:' + t.key; }
    const w = who ? rlHit(who, 240, 60e3) : rlHit('gip:' + ipOf(req), 120, 60e3); if(w) return TOO(w, 'Gate 请求太频繁'); }
  if(!GATE_OK.has(p)) return new Response(JSON.stringify({err:'不允许的接口 '+p}),{status:403,headers:H});
  if(!/^[\w.%=&\-!,:]*$/.test(q)||q.length>500) return new Response(JSON.stringify({err:'参数不合法'}),{status:400,headers:H});
  if(!/^[0-9a-f]{16,64}$/i.test(b.k||'')||!/^[0-9a-f]{128}$/i.test(b.s||'')||!/^\d{10}$/.test(b.t||'')) return new Response(JSON.stringify({err:'签名参数不合法'}),{status:400,headers:H});
  try{
    const r=await fetch('https://api.gateio.ws'+p+(q?'?'+q:''),{headers:{KEY:b.k,SIGN:b.s,Timestamp:b.t,Accept:'application/json','Content-Type':'application/json'}});
    return new Response(await r.text(),{status:r.status,headers:H});
  }catch(e){ return new Response(JSON.stringify({err:'服务器连不上 Gate：'+(e&&e.message||e)}),{status:502,headers:H}); }
}

// ======================= 挂单热力（多交易所现货订单簿）=======================
// /ob/raw?ex=binance&b=BTC  把交易所公开深度原样转发（浏览器直连失败时用；需要授权 token）
// /ob/hist?b=BTC&h=72       取历史快照（D1）；/ob/list GET 看历史名单、POST 改名单（最多 6 个，需要 token）
// /ob/probe                 连通性检查：服务器能连上哪些交易所、数据库和定时任务是否就绪（公开，限频）
// 定时任务：每分钟轮流采名单里的一个品种，按交易所、按价位分档累加；每满 10 分钟取平均写一行进 D1（表 ob2），保留 7 天
const OB_EX = {
  // 币安的主站网关会拒绝 Cloudflare 的服务器 IP（403），依次试：谷歌云节点、行情专用域名、主站
  binance: {n: 'Binance', u: b => [`https://api-gcp.binance.com/api/v3/depth?symbol=${b}USDT&limit=5000`, `https://data-api.binance.vision/api/v3/depth?symbol=${b}USDT&limit=5000`, `https://api.binance.com/api/v3/depth?symbol=${b}USDT&limit=5000`]},
  okx: {n: 'OKX', u: b => [`https://www.okx.com/api/v5/market/books-full?instId=${b}-USDT&sz=5000`]},
  bybit: {n: 'Bybit', u: b => [`https://api.bybit.com/v5/market/orderbook?category=spot&symbol=${b}USDT&limit=200`]},
  gate: {n: 'Gate', u: b => [`https://api.gateio.ws/api/v4/spot/order_book?currency_pair=${b}_USDT&limit=1000`]},
  kraken: {n: 'Kraken', u: b => [`https://api.kraken.com/0/public/Depth?pair=${b === 'BTC' ? 'XBT' : b}USD&count=500`]},
  upbit: {n: 'Upbit', u: b => [`https://api.upbit.com/v1/orderbook?markets=USDT-${b}`]}
};
const OB_MAX_LIST = 6, OB_KEEP = 7 * 864e5;
function obParse(ex, j){
  const N = a => (a || []).map(x => Array.isArray(x) ? [+x[0], +x[1]] : [+x.price, +x.size]).filter(x => x[0] > 0 && x[1] > 0);
  if(ex === 'binance' || ex === 'gate') return {b: N(j.bids), a: N(j.asks)};
  if(ex === 'okx'){ const d = j.data && j.data[0]; return d ? {b: N(d.bids), a: N(d.asks)} : null; }
  if(ex === 'bybit'){ const r = j.result; return r ? {b: N(r.b), a: N(r.a)} : null; }
  if(ex === 'kraken'){ const r = j.result && Object.values(j.result)[0]; return r ? {b: N(r.bids), a: N(r.asks)} : null; }
  if(ex === 'upbit'){ const u = j[0] && j[0].orderbook_units; return u ? {b: u.map(x => [+x.bid_price, +x.bid_size]), a: u.map(x => [+x.ask_price, +x.ask_size])} : null; }
  return null;
}
async function obFetch(ex, b, ms){
  const urls = OB_EX[ex].u(b); let last = '';
  for(const u of urls){
    const ctl = new AbortController(), tm = setTimeout(() => ctl.abort(), ms || 8000);
    try{ const r = await fetch(u, {signal: ctl.signal, headers: {'user-agent': 'Mozilla/5.0', accept: 'application/json'}}); clearTimeout(tm); if(r.ok) return {ok: true, r, host: new URL(u).host}; last = (last ? last + '；' : '') + new URL(u).host + ' HTTP ' + r.status; }
    catch(e){ clearTimeout(tm); last = (last ? last + '；' : '') + new URL(u).host + ' ' + (e.name === 'AbortError' ? '超时' : e.message); }
  }
  return {ok: false, err: last};
}
function obStep(px){ const raw = px * .0025, e = Math.pow(10, Math.floor(Math.log10(raw))), f = raw / e; return (f < 1.5 ? 1 : f < 3.5 ? 2.5 : f < 7.5 ? 5 : 10) * e; }
// 分档：以当前各家中间价的中位数为中心，上下 10% 内按 step 分档，单位是美元（价 × 量）
// 每家交易所单独记：中间价、可见深度范围（%）、按价位分档的买卖金额、现价 ±0.5/1/2/5% 内的买卖合计
const OB_R = [.5, 1, 2, 5];
function obRec(books, step){
  const mids = Object.values(books).map(x => (x.b[0][0] + x.a[0][0]) / 2).sort((p, q) => p - q);
  if(!mids.length) return null; const mid = mids[Math.floor(mids.length / 2)], s = step || obStep(mid), lo = mid * .9, hi = mid * 1.1, x = {};
  for(const ex in books){ const bk = books[ex]; bk.b.sort((p, q) => q[0] - p[0]); bk.a.sort((p, q) => p[0] - q[0]);
    const m = (bk.b[0][0] + bk.a[0][0]) / 2, B = {}, A = {}, e = OB_R.map(() => [0, 0]); let mn = m, mx = m;
    for(const [p, q] of bk.b){ const v = p * q; if(p < mn) mn = p; if(p >= lo){ const k = Math.floor(p / s + 1e-9); B[k] = (B[k] || 0) + v; } for(let i = 0; i < 4; i++) if(p >= m * (1 - OB_R[i] / 100)) e[i][0] += v; }
    for(const [p, q] of bk.a){ const v = p * q; if(p > mx) mx = p; if(p <= hi){ const k = Math.floor(p / s + 1e-9); A[k] = (A[k] || 0) + v; } for(let i = 0; i < 4; i++) if(p <= m * (1 + OB_R[i] / 100)) e[i][1] += v; }
    x[ex] = {m, dl: (m - mn) / m * 100, du: (mx - m) / m * 100, B, A, e};
  }
  return {m: mid, s, x};
}
// 10 分钟累加器（存在 obcfg 里）：样本相加，写库时除以每家交易所各自的样本数
function obAccAdd(acc, rec){
  acc.n = (acc.n || 0) + 1; acc.x = acc.x || {};
  for(const ex in rec.x){ const r = rec.x[ex], a = acc.x[ex] || (acc.x[ex] = {n: 0, m: 0, dl: 1e9, du: 1e9, B: {}, A: {}, e: OB_R.map(() => [0, 0])});
    a.n++; a.m += r.m; a.dl = Math.min(a.dl, r.dl); a.du = Math.min(a.du, r.du);
    for(const k in r.B) a.B[k] = (a.B[k] || 0) + r.B[k]; for(const k in r.A) a.A[k] = (a.A[k] || 0) + r.A[k];
    r.e.forEach((v, i) => { a.e[i][0] += v[0]; a.e[i][1] += v[1]; }); }
  return acc;
}
function obAccRow(acc){
  const x = {}, ms = [];
  for(const ex in acc.x){ const a = acc.x[ex], ks = Object.keys(a.B).concat(Object.keys(a.A)).map(Number); if(!ks.length) continue;
    const k0 = Math.min(...ks), k1 = Math.max(...ks), arr = M => { const r = new Array(k1 - k0 + 1).fill(0); for(const k in M) r[k - k0] = Math.round(M[k] / a.n); return r; };
    x[ex] = {n: a.n, m: +(a.m / a.n).toPrecision(10), dl: +a.dl.toFixed(3), du: +a.du.toFixed(3), k0, b: arr(a.B), a: arr(a.A), e: a.e.map(v => [Math.round(v[0] / a.n), Math.round(v[1] / a.n)])}; ms.push(x[ex].m); }
  if(!ms.length) return null; ms.sort((p, q) => p - q);
  return {s: acc.s, m: ms[Math.floor(ms.length / 2)], n: acc.n, x};
}
async function obDb(env){ if(!env.DB) return null; if(!obDb.ok){ await env.DB.batch([env.DB.prepare('CREATE TABLE IF NOT EXISTS ob2 (sym TEXT NOT NULL, t INTEGER NOT NULL, d TEXT NOT NULL, PRIMARY KEY (sym, t))'), env.DB.prepare('CREATE TABLE IF NOT EXISTS obcfg (k TEXT PRIMARY KEY, v TEXT)')]); obDb.ok = 1; } return env.DB; }
async function obCfg(db, k, v){ if(v === undefined){ const r = await db.prepare('SELECT v FROM obcfg WHERE k = ?').bind(k).first(); return r ? JSON.parse(r.v) : null; } await db.prepare('INSERT INTO obcfg (k, v) VALUES (?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v').bind(k, JSON.stringify(v)).run(); }
async function obList(db){ const l = await obCfg(db, 'list'); return Array.isArray(l) && l.length ? l : ['BTC', 'ETH']; }
async function obCron(env, now){
  const db = await obDb(env); if(!db) return; now = now || Date.now();
  const list = await obList(db), sym = list[Math.floor(now / 60e3) % list.length], books = {}, st = {};
  await Promise.all(Object.keys(OB_EX).map(async ex => { const f = await obFetch(ex, sym, 7000); if(!f.ok){ st[ex] = f.err; return; } try{ const bk = obParse(ex, await f.r.json()); if(bk && bk.b.length && bk.a.length){ books[ex] = bk; st[ex] = 'ok'; } else st[ex] = '无数据'; }catch(e){ st[ex] = '解析失败'; } }));
  const steps = (await obCfg(db, 'step')) || {}, rec = obRec(books, steps[sym]), slot = Math.floor(now / 600e3) * 600e3;
  if(rec && !steps[sym]){ steps[sym] = rec.s; await obCfg(db, 'step', steps); }
  let acc = await obCfg(db, 'acc:' + sym), wrote = 0;
  if(acc && acc.t !== slot){ const row = obAccRow(acc); if(row){ await db.prepare('INSERT OR REPLACE INTO ob2 (sym, t, d) VALUES (?, ?, ?)').bind(sym, acc.t, JSON.stringify(row)).run(); wrote = 1; } acc = null; }
  if(rec){ acc = obAccAdd(acc || {t: slot, s: rec.s}, rec); }
  if(acc) await obCfg(db, 'acc:' + sym, acc);
  await obCfg(db, 'last', {at: now, sym, st, ok: !!rec, 本段样本: acc ? acc.n : 0, 写入: wrote});
  if(Math.floor(now / 60e3) % 60 === 0) await db.prepare('DELETE FROM ob2 WHERE t < ?').bind(now - OB_KEEP).run();
}
async function obRoute(req, env, p, url){
  const CH = {'access-control-allow-origin': '*', 'access-control-allow-methods': 'GET,POST,OPTIONS', 'access-control-allow-headers': 'content-type,x-wl-tk', 'access-control-max-age': '86400'};
  const JR = (o, c, cc) => new Response(JSON.stringify(o), {status: c || 200, headers: Object.assign({'content-type': 'application/json;charset=utf-8', 'cache-control': cc || 'no-store'}, CH)});
  if(req.method === 'OPTIONS') return new Response(null, {headers: CH});
  const sym = String(url.searchParams.get('b') || 'BTC').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 12) || 'BTC';
  if(p === '/ob/probe'){
    const w = rlHit('obp:' + ipOf(req), 20, 3600e3); if(w) return JR({ok: 0, err: '检查太频繁，稍后再试'}, 429);
    const res = {}; await Promise.all(Object.keys(OB_EX).map(async ex => { const t0 = Date.now(), f = await obFetch(ex, sym, 8000); if(!f.ok){ res[ex] = {ok: 0, err: f.err}; return; } try{ const bk = obParse(ex, await f.r.json()); res[ex] = bk && bk.b.length ? {ok: 1, 档数: bk.b.length + bk.a.length, 买一: bk.b[0][0], 卖一: bk.a[0][0], 毫秒: Date.now() - t0, 地址: f.host} : {ok: 0, err: '无数据'}; }catch(e){ res[ex] = {ok: 0, err: '解析失败'}; } }));
    let db = null, last = null, rows = 0, list = null; try{ db = await obDb(env); if(db){ last = await obCfg(db, 'last'); list = await obList(db); const r = await db.prepare('SELECT COUNT(*) AS n FROM ob2').first(); rows = r ? r.n : 0; } }catch(e){ db = null; last = {err: e.message}; }
    return JR({品种: sym, 交易所: res, 数据库: db ? '已连接' : '未配置（第二步再配）', 历史名单: list, 已存快照: rows, 最近一次定时采样: last ? Object.assign({}, last, {距今秒: last.at ? Math.round((Date.now() - last.at) / 1000) : null}) : '还没有（定时任务未配置或未运行）'});
  }
  const tk = await verifyToken(req.headers.get('x-wl-tk'), env.TOKEN_SECRET); if(!tk || !tk.key) return JR({ok: 0, err: '需要在已授权的 App 里使用'}, 401);
  if(p === '/ob/raw'){
    const ex = url.searchParams.get('ex'); if(!OB_EX[ex]) return JR({ok: 0, err: '不支持的交易所'}, 400);
    const w = rlHit('obr:' + tk.key, 900, 3600e3); if(w) return JR({ok: 0, err: '请求太频繁'}, 429);
    const f = await obFetch(ex, sym, 8000); if(!f.ok) return JR({ok: 0, err: OB_EX[ex].n + '：' + f.err}, 502);
    return new Response(f.r.body, {status: 200, headers: Object.assign({'content-type': 'application/json', 'cache-control': 'no-store'}, CH)});
  }
  const db = await obDb(env); if(!db) return JR({ok: 0, err: '服务器还没配置历史数据库', nodb: 1}, 503);
  if(p === '/ob/hist'){
    const w = rlHit('obh:' + tk.key, 240, 3600e3); if(w) return JR({ok: 0, err: '请求太频繁'}, 429);
    const h = Math.max(1, Math.min(168, +url.searchParams.get('h') || 72)), since = Math.max(+url.searchParams.get('since') || 0, Date.now() - h * 3600e3);
    const r = await db.prepare('SELECT t, d FROM ob2 WHERE sym = ? AND t > ? ORDER BY t').bind(sym, since).all();
    return JR({ok: 1, v: 2, sym, rows: (r.results || []).map(x => [x.t, JSON.parse(x.d)])});
  }
  if(p === '/ob/list'){
    if(req.method === 'POST'){ let b = {}; try{ b = await req.json(); }catch(e){} const l = [...new Set((b.list || []).map(x => String(x).toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 12)).filter(Boolean))];
      if(!l.length) return JR({ok: 0, err: '名单不能为空'}, 400); if(l.length > OB_MAX_LIST) return JR({ok: 0, err: `最多 ${OB_MAX_LIST} 个品种`}, 400);
      await obCfg(db, 'list', l); return JR({ok: 1, list: l}); }
    return JR({ok: 1, list: await obList(db), max: OB_MAX_LIST, last: await obCfg(db, 'last')});
  }
  return JR({ok: 0, err: 'not found'}, 404);
}
