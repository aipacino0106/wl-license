/* 看盘授权服务器 · Cloudflare Worker
 * 功能：随机密钥激活、谷歌验证器(TOTP)登录、72 小时免验证码无感登录、设备绑定（换端拒绝）、
 *       有效期（7天/1月/3月/6月/1年/永久）、到期/吊销自动失效、应用加密包按需下发（无感更新）。
 * 存储：一个 KV 命名空间，绑定名 LIC。
 * 环境变量（Secrets）：ADMIN_PASS（管理密码）、TOKEN_SECRET（令牌签名密钥，随便一长串）。
 */
const B32 = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ234567';
const DUR = { '7d': 7*86400, '1m': 30*86400, '3m': 90*86400, '6m': 180*86400, '1y': 365*86400, 'perm': 0 };
const DUR_LABEL = { '7d':'7天', '1m':'1个月', '3m':'3个月', '6m':'6个月', '1y':'1年', 'perm':'永久' };
const SESSION_MS = 72*3600*1000; // 72 小时免验证码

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
async function loadKey(env,key){
  const raw = await env.LIC.get('k:'+key); if(!raw) return {rec:null,state:'missing'};
  const rec = JSON.parse(raw);
  if(rec.revoked) return {rec,state:'revoked'};
  if(rec.exp && Date.now()>rec.exp) return {rec,state:'expired'};
  return {rec,state:rec.device?'active':'unused'};
}

// ---- 应用版本：保留最近 5 个版本，可回滚；正文按版本号单独存放 ----
const bodyKey = id => id==='legacy' ? 'app:current' : 'app:b:'+id;
let META = {v:null, at:0};                       // 本节点内存缓存 20 秒，减少数据库读取
async function readMeta(env, fresh){
  if(!fresh && META.v && Date.now()-META.at < 20000) return META.v;
  let m = null; const raw = await env.LIC.get('app:meta', fresh ? undefined : {cacheTtl:60});
  if(raw){ try{ m = JSON.parse(raw); }catch(e){} }
  if(!m){ const lv = await env.LIC.get('app:ver'); if(lv !== null) m = {cur:'legacy', hist:[{id:'legacy', label:lv||'旧版', len:0, at:0}]}; }  // 兼容第一版存法
  META = {v:m, at:Date.now()}; return m;
}
async function cacheKey(env,key,id){ return b64(await hmac(enc(env.TOKEN_SECRET), enc('ck|'+key+'|'+id), 'SHA-256')); }
// 登录成功后的回复：只发版本号和本地缓存的解密钥匙；本地缓存版本不对时才附上一次性下载凭证
async function appReply(env, key, have){
  const m = await readMeta(env), cur = m && m.hist.find(h => h.id === m.cur);
  if(!cur) return {id:'', label:'', app: have === undefined ? '' : undefined};
  const out = {id:cur.id, label:cur.label, ck: await cacheKey(env,key,cur.id), need: have !== cur.id};
  if(have === undefined) out.app = (await env.LIC.get(bodyKey(cur.id))) || '';            // 兼容旧加载器
  else if(out.need) out.tk = await signToken({k:key, id:cur.id, exp:Date.now()+120000}, env.TOKEN_SECRET+'|app');
  return out;
}

async function handleAuth(env,body){
  const {key,device,code,have}=body||{};
  if(!key||!device) return J({ok:false,err:'缺少参数'},400);
  const {rec,state}=await loadKey(env,key);
  if(state==='missing') return J({ok:false,err:'密钥无效或已被删除'},403);
  if(state==='revoked') return J({ok:false,err:'密钥已被吊销'},403);
  if(state==='expired') return J({ok:false,err:'密钥已到期'},403);
  if(rec.device && rec.device!==device) return J({ok:false,err:'该密钥已在其他设备激活，无法在本设备使用'},403);
  if(!await totpVerify(rec.secret,code)) return J({ok:false,err:'谷歌验证码错误'},403);
  if(!rec.device){ rec.device=device; rec.activated=Date.now(); rec.exp = DUR[rec.dur] ? rec.activated + DUR[rec.dur]*1000 : 0; await putRec(env,key,rec); }
  const token=await signToken({key,device,exp:Date.now()+SESSION_MS}, env.TOKEN_SECRET);
  return J({ok:true,token,exp:rec.exp, ...await appReply(env,key,have)});
}

async function handleSession(env,body){
  const {token,device,have}=body||{};
  const t=await verifyToken(token,env.TOKEN_SECRET);
  if(!t||t.device!==device) return J({ok:false,need:true});                 // 令牌过期（72 小时）→ 重新输验证码
  const {rec,state}=await loadKey(env,t.key);
  const why = {missing:'授权已被收回', revoked:'密钥已被吊销', expired:'密钥已到期'}[state] || (rec && rec.device!==device ? '该密钥已在其他设备激活' : '');
  if(why) return J({ok:false,need:true,err:why,dead:true});                 // 被删/吊销/到期/换绑 → 失效
  return J({ok:true,exp:rec.exp, ...await appReply(env,t.key,have)});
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
    const rec={dur,secret,created:Date.now(),device:null,activated:null,exp:null,revoked:false,label:String(body.label||'').slice(0,40)};
    await putRec(env,key,rec);
    return J({ok:true,key,secret,otpauth:otpUrl(key,rec),dur,durLabel:DUR_LABEL[dur]});
  }
  if(action==='list'){
    const out=[]; let cursor, done=false;
    while(!done){ const r=await env.LIC.list({prefix:'k:',cursor}); for(const k of r.keys){ const rec = k.metadata || JSON.parse(await env.LIC.get(k.name)); const key=k.name.slice(2);
      let state='unused'; if(rec.revoked)state='revoked'; else if(rec.exp&&Date.now()>rec.exp)state='expired'; else if(rec.device)state='active';
      out.push({key,dur:rec.dur,durLabel:DUR_LABEL[rec.dur],label:rec.label,created:rec.created,activated:rec.activated,exp:rec.exp,device:rec.device?rec.device.slice(0,8):null,state,secret:rec.secret,otpauth:otpUrl(key,rec)}); }
      cursor=r.cursor; done=r.list_complete; }
    out.sort((a,b)=>b.created-a.created);
    return J({ok:true,keys:out,meta:await readMeta(env,true)});
  }
  const edit = async fn => { const raw=await env.LIC.get('k:'+body.key); if(raw){ const rec=JSON.parse(raw); fn(rec); await putRec(env,body.key,rec); } return J({ok:true}); };
  if(action==='del'){ await env.LIC.delete('k:'+body.key); return J({ok:true}); }
  if(action==='revoke') return edit(rec => { rec.revoked=!!body.on; });
  if(action==='unbind') return edit(rec => { rec.device=null; rec.activated=null; rec.exp=null; });
  if(action==='upload'){
    const app=String(body.app||''); if(app.length<100) return J({ok:false,err:'文件内容不对'},400);
    const old = await readMeta(env,true), id = Date.now().toString(36)+Math.random().toString(36).slice(2,6);
    const entry = {id, label:String(body.ver||new Date().toISOString().slice(0,16)), len:app.length, at:Date.now()};
    await env.LIC.put(bodyKey(id), app);
    const hist = old ? old.hist : [], curOld = old && hist.find(h => h.id === old.cur);
    const keep = [entry, ...(curOld ? [curOld] : []), ...hist.filter(h => h !== curOld)].slice(0,5);
    await env.LIC.put('app:meta', JSON.stringify({cur:id, hist:keep}));
    for(const h of hist) if(!keep.includes(h)) await env.LIC.delete(bodyKey(h.id));
    META = {v:null, at:0};
    return J({ok:true,len:app.length,id});
  }
  if(action==='setver'){
    const m = await readMeta(env,true); if(!m || !m.hist.some(h => h.id === body.id)) return J({ok:false,err:'版本不存在'},400);
    m.cur = body.id; await env.LIC.put('app:meta', JSON.stringify(m)); META = {v:null, at:0}; return J({ok:true});
  }
  return J({ok:false,err:'未知操作'},400);
}
const otpUrl = (key,rec) => `otpauth://totp/${encodeURIComponent('看盘')}:${encodeURIComponent(rec.label||key)}?secret=${rec.secret}&issuer=${encodeURIComponent('看盘')}&period=30&digits=6`;

export default {
  async fetch(req,env){
    const url=new URL(req.url), p=url.pathname;
    if(req.method==='OPTIONS') return J({ok:true});
    const readJSON = async () => { try{ return await req.json(); }catch(e){ return {}; } };
    try{
      if(p==='/api/auth'&&req.method==='POST') return handleAuth(env,await readJSON());
      if(p==='/api/session'&&req.method==='POST') return handleSession(env,await readJSON());
      if(p==='/api/app'&&req.method==='GET') return handleApp(env,url);
      if(p.startsWith('/api/admin/')&&req.method==='POST'){
        if(!env.ADMIN_PASS) return J({ok:false,err:'服务器还没设置管理密码：请在 Cloudflare 的 Runtime variables and secrets 里添加 ADMIN_PASS'},500);
        if(req.headers.get('x-admin-pass')!==env.ADMIN_PASS) return J({ok:false,err:'管理密码错误'},401);
        return handleAdmin(env,p.slice('/api/admin/'.length),await readJSON());
      }
      if(p==='/admin'||p==='/') return TXT(ADMIN_HTML.replace('__ORIGIN__',url.origin));
      if(p==='/loader') return TXT(LOADER_HTML.replace(/__SERVER__/g,url.origin));
      return J({ok:false,err:'not found'},404);
    }catch(e){ return J({ok:false,err:'服务器错误：'+e.message},500); }
  }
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
    <input id="label" placeholder="备注（可选，如 客户A）" style="flex:1"><button onclick="gen()">生成密钥</button></div>
  <div id="genOut"></div>

  <h2>应用版本（上传新版本后，用户下次打开自动更新；保留最近 5 个版本，可一键回滚）</h2>
  <div class="card"><div class="row"><input id="file" type="file" accept=".html,text/html" style="flex:1"><button id="upbtn" onclick="upload()">上传为新版本</button></div>
    <div class="mini" id="vinfo" style="margin-top:10px"></div>
    <table id="vtbl" style="margin-top:6px"><tbody></tbody></table></div>

  <h2>密钥库 <button class="gh" onclick="dl()" style="font-size:12px;padding:5px 10px">下载用户加载器文件</button> <button class="gh" onclick="list()" style="font-size:12px;padding:5px 10px">刷新</button></h2>
  <div id="expireTip"></div>
  <table id="tbl"><thead><tr><th>密钥</th><th>时长</th><th>状态</th><th>到期</th><th>设备</th><th>备注</th><th></th></tr></thead><tbody></tbody></table>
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
function qrCard(title,key,secret,otpauth,note){return '<div class="row" style="align-items:flex-start"><div class="qr" data-otp="'+esc(otpauth)+'"></div><div style="flex:1;min-width:220px"><div class="mini">'+title+'</div><div class="mono" style="font-size:18px;margin:4px 0 12px;user-select:all">'+esc(key)+'</div><div class="mini">谷歌验证器：扫左侧二维码，或手动输入种子</div><div class="mono" style="font-size:12px;word-break:break-all;user-select:all;margin-top:4px">'+esc(secret)+'</div><div class="mini" style="margin-top:10px">'+note+'</div></div></div>';}
function drawQr(root){root.querySelectorAll('.qr[data-otp]').forEach(e=>{e.innerHTML='';new QRCode(e,{text:e.dataset.otp,width:150,height:150});});}
async function gen(){const dur=document.getElementById('dur').value,label=document.getElementById('label').value;const r=await api('gen',{dur,label});if(!r.ok){alert(r.err);return;}
  const o=document.getElementById('genOut');o.innerHTML='<div class="card">'+qrCard('授权密钥（发给用户）',r.key,r.secret,r.otpauth,'有效期 '+r.durLabel+'，用户首次输入密钥 + 验证码激活并绑定设备。')+'</div>';drawQr(o);list();}
function showQr(k){const b=document.getElementById('mbox');b.innerHTML=qrCard('授权密钥'+(k.label?'（'+esc(k.label)+'）':''),k.key,k.secret,k.otpauth,'用户换手机、验证器丢失时，让他重新扫这个二维码即可（密钥和设备绑定不变）。')+'<div style="text-align:right;margin-top:12px"><button class="gh" onclick="document.getElementById(\'mask\').style.display=\'none\'">关闭</button></div>';drawQr(b);document.getElementById('mask').style.display='flex';}
async function list(){const r=await api('list');if(r.ok)render(r);}
function render(r){
  const m=r.meta, vt=document.querySelector('#vtbl tbody'); vt.innerHTML='';
  if(!m){document.getElementById('vinfo').innerHTML='<span class=warn>尚未上传应用，请先上传一个看盘 HTML，否则用户登录后打不开。</span>';}
  else{ const cur=m.hist.find(h=>h.id===m.cur); document.getElementById('vinfo').innerHTML='当前版本：<b>'+esc(cur?cur.label:'—')+'</b>'+(cur&&cur.len?'（'+(cur.len/1024|0)+' KB）':'')+'　·　上传或切换后约 1–2 分钟内对所有用户生效';
    m.hist.forEach(h=>{const tr=document.createElement('tr');const isCur=h.id===m.cur;
      tr.innerHTML='<td>'+esc(h.label)+'</td><td class=mini>'+(h.len?(h.len/1024|0)+' KB':'')+'</td><td class=mini>'+fmt(h.at)+'</td><td>'+(isCur?'<span class="tag cur">当前</span>':'')+'</td><td></td>';
      if(!isCur){const b=document.createElement('button');b.className='act';b.textContent='回滚到这个版本';b.onclick=async()=>{if(confirm('所有用户下次打开时将使用「'+h.label+'」，确定吗？')){const x=await api('setver',{id:h.id});if(!x.ok)alert(x.err);list();}};tr.lastChild.appendChild(b);}
      vt.appendChild(tr);}); }
  const exp=r.keys.filter(k=>k.state==='expired');
  document.getElementById('expireTip').innerHTML = exp.length? '<div class="card" style="border-color:#3a2530"><span class=warn>⚠ 有 '+exp.length+' 个密钥已到期</span>，建议删除以保持库干净（到期密钥已自动拒绝登录）。</div>':'';
  const tb=document.querySelector('#tbl tbody');tb.innerHTML='';
  r.keys.forEach(k=>{const tr=document.createElement('tr');
    tr.innerHTML='<td class="mono" style="user-select:all">'+esc(k.key)+'</td><td>'+esc(k.durLabel)+'</td><td><span class="tag '+k.state+'">'+({unused:'未使用',active:'使用中',expired:'已到期',revoked:'已吊销'})[k.state]+'</span></td><td class=mini>'+(k.exp?fmt(k.exp):(k.dur==='perm'?'永久':'—'))+'</td><td class="mini mono">'+esc(k.device||'—')+'</td><td class=mini>'+esc(k.label||'')+'</td><td class=row></td>';
    const cell=tr.lastChild;
    const mk=(t,cls,fn)=>{const b=document.createElement('button');b.className=cls;b.textContent=t;b.onclick=fn;cell.appendChild(b);};
    mk('二维码','act',()=>showQr(k));
    if(k.device) mk('解绑设备','act',async()=>{if(confirm('解绑后该密钥可在新设备重新激活'))await api('unbind',{key:k.key}).then(list);});
    mk(k.state==='revoked'?'恢复':'吊销','act',async()=>{await api('revoke',{key:k.key,on:k.state!=='revoked'}).then(list);});
    mk('删除','del',async()=>{if(confirm('删除后该用户下次联网即失效，不可恢复'))await api('del',{key:k.key}).then(list);});
    tb.appendChild(tr);});
}
async function upload(){const f=document.getElementById('file').files[0];if(!f){alert('请选择 HTML 文件');return;}const btn=document.getElementById('upbtn');btn.disabled=true;btn.textContent='上传中…';
  try{const app=await f.text();const ver=f.name.replace(/\.html$/i,'');const r=await api('upload',{app,ver});if(r.ok){alert('已上传新版本，用户下次打开自动更新');list();}else alert(r.err);}
  finally{btn.disabled=false;btn.textContent='上传为新版本';}}
function dl(){fetch(SERVER+'/loader').then(r=>r.text()).then(t=>{const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([t],{type:'text/html'}));a.download='看盘.html';a.click();});}
document.getElementById('pass').addEventListener('keydown',e=>{if(e.key==='Enter')login();});
</script></body></html>`;
