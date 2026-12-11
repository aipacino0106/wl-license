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

async function handleAuth(env,body){
  const {key,device,code,have}=body||{}, ch=chOf(body&&body.ch);
  if(!key||!device) return J({ok:false,err:'缺少参数'},400);
  const {rec,state}=await loadKey(env,key);
  if(state==='missing') return J({ok:false,err:'密钥无效或已被删除'},403);
  if(state==='revoked') return J({ok:false,err:'密钥已被吊销'},403);
  if(state==='expired') return J({ok:false,err:'密钥已到期'},403);
  if(chOf(rec.ch)!==ch) return J({ok:false,err:'这是'+CHS[chOf(rec.ch)]+'的密钥，不能在'+CHS[ch]+'使用'},403);
  if(rec.device && rec.device!==device) return J({ok:false,err:'该密钥已在其他设备激活，无法在本设备使用'},403);
  if(!await totpVerify(rec.secret,code)) return J({ok:false,err:'谷歌验证码错误'},403);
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
    const app=String(body.app||''); if(app.length<100) return J({ok:false,err:'文件内容不对'},400);
    const ch = chOf(body.ch), old = await readMeta(env,true,ch), id = Date.now().toString(36)+Math.random().toString(36).slice(2,6);
    const entry = {id, label:String(body.ver||new Date().toISOString().slice(0,16)), len:app.length, at:Date.now()};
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
      if(p==='/mloader') return TXT(MLOADER_HTML.replace(/__SERVER__/g,url.origin));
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
  <div class="row"><select id="gch"><option value="pc">电脑版密钥</option><option value="m">手机版密钥</option></select><select id="dur"><option value="7d">7 天</option><option value="1m" selected>1 个月</option><option value="3m">3 个月</option><option value="6m">6 个月</option><option value="1y">1 年</option><option value="perm">永久</option></select>
    <input id="label" placeholder="备注（可选，如 客户A）" style="flex:1"><button onclick="gen()">生成密钥</button></div>
  <div id="genOut"></div>

  <h2>应用版本（上传新版本后，用户下次打开自动更新；电脑版、手机版各保留最近 5 个版本，可一键回滚）</h2>
  <div class="card"><div class="mini" style="margin-bottom:8px;color:#e6e8ec;font-weight:600">电脑版</div><div class="row"><input id="file_pc" type="file" accept=".html,text/html" style="flex:1"><button id="upbtn_pc" onclick="upload('pc')">上传电脑版</button></div>
    <div class="mini" id="vinfo_pc" style="margin-top:10px"></div>
    <table id="vtbl_pc" style="margin-top:6px"><tbody></tbody></table></div>
  <div class="card"><div class="mini" style="margin-bottom:8px;color:#e6e8ec;font-weight:600">手机版 <button class="gh" onclick="dlm()" style="font-size:12px;padding:4px 9px;margin-left:6px">下载手机版入口 index.html</button></div><div class="row"><input id="file_m" type="file" accept=".html,text/html" style="flex:1"><button id="upbtn_m" onclick="upload('m')">上传手机版</button></div>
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
async function gen(){const dur=document.getElementById('dur').value,label=document.getElementById('label').value,ch=document.getElementById('gch').value;const r=await api('gen',{dur,label,ch});if(!r.ok){alert(r.err);return;}
  const o=document.getElementById('genOut');o.innerHTML='<div class="card">'+qrCard('授权密钥（发给用户）',r.key,r.secret,r.otpauth,(r.ch==='m'?'【手机版】':'【电脑版】')+'有效期 '+r.durLabel+'，用户首次输入密钥 + 验证码激活并绑定设备。'+(r.ch==='m'?'手机版每 7 天输一次验证码。':''))+'</div>';drawQr(o);list();}
function showQr(k){const b=document.getElementById('mbox');b.innerHTML=qrCard('授权密钥'+(k.label?'（'+esc(k.label)+'）':''),k.key,k.secret,k.otpauth,'用户换手机、验证器丢失时，让他重新扫这个二维码即可（密钥和设备绑定不变）。')+'<div style="text-align:right;margin-top:12px"><button class="gh" onclick="document.getElementById(\'mask\').style.display=\'none\'">关闭</button></div>';drawQr(b);document.getElementById('mask').style.display='flex';}
async function list(){const r=await api('list');if(r.ok)render(r);}
function renderVer(ch,m){
  const vt=document.querySelector('#vtbl_'+ch+' tbody'), vi=document.getElementById('vinfo_'+ch); vt.innerHTML='';
  if(!m){vi.innerHTML='<span class=warn>尚未上传'+(ch==='m'?'手机版':'电脑版')+'应用，'+(ch==='m'?'手机用户':'用户')+'登录后会打不开。</span>';return;}
  const cur=m.hist.find(h=>h.id===m.cur); vi.innerHTML='当前版本：<b>'+esc(cur?cur.label:'—')+'</b>'+(cur&&cur.len?'（'+(cur.len/1024|0)+' KB）':'')+'　·　上传或切换后约 1–2 分钟内生效';
  m.hist.forEach(h=>{const tr=document.createElement('tr');const isCur=h.id===m.cur;
    tr.innerHTML='<td>'+esc(h.label)+'</td><td class=mini>'+(h.len?(h.len/1024|0)+' KB':'')+'</td><td class=mini>'+fmt(h.at)+'</td><td>'+(isCur?'<span class="tag cur">当前</span>':'')+'</td><td></td>';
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
    mk('二维码','act',()=>showQr(k));
    if(k.device) mk('解绑设备','act',async()=>{if(confirm('解绑后该密钥可在新设备重新激活'))await api('unbind',{key:k.key}).then(list);});
    mk(k.state==='revoked'?'恢复':'吊销','act',async()=>{await api('revoke',{key:k.key,on:k.state!=='revoked'}).then(list);});
    mk('删除','del',async()=>{if(confirm('删除后该用户下次联网即失效，不可恢复'))await api('del',{key:k.key}).then(list);});
    tb.appendChild(tr);});
}
async function upload(ch){const f=document.getElementById('file_'+ch).files[0];if(!f){alert('请选择 HTML 文件');return;}const btn=document.getElementById('upbtn_'+ch);const t0=btn.textContent;btn.disabled=true;btn.textContent='上传中…';
  try{const app=await f.text();const ver=f.name.replace(/\.html$/i,'');const r=await api('upload',{app,ver,ch});if(r.ok){alert('已上传'+(ch==='m'?'手机版':'电脑版')+'新版本，用户下次打开自动更新');list();}else alert(r.err);}
  finally{btn.disabled=false;btn.textContent=t0;}}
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
