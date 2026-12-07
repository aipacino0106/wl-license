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

// 读取并判定一个密钥记录的当前状态；返回 {rec, state}
async function loadKey(env,key){
  const raw = await env.LIC.get('k:'+key); if(!raw) return {rec:null,state:'missing'};
  const rec = JSON.parse(raw);
  if(rec.revoked) return {rec,state:'revoked'};
  if(rec.exp && Date.now()>rec.exp) return {rec,state:'expired'};
  return {rec,state:rec.device?'active':'unused'};
}

async function handleAuth(env,body){
  const {key,device,code}=body||{};
  if(!key||!device) return J({ok:false,err:'缺少参数'},400);
  const {rec,state}=await loadKey(env,key);
  if(state==='missing') return J({ok:false,err:'密钥无效或已被删除'},403);
  if(state==='revoked') return J({ok:false,err:'密钥已被吊销'},403);
  if(state==='expired') return J({ok:false,err:'密钥已到期'},403);
  // 设备绑定校验
  if(rec.device && rec.device!==device) return J({ok:false,err:'该密钥已在其他设备激活，无法在本设备使用'},403);
  // 验证码校验
  if(!await totpVerify(rec.secret,code)) return J({ok:false,err:'谷歌验证码错误'},403);
  // 首次激活：绑定设备 + 计算到期
  if(!rec.device){
    rec.device=device; rec.activated=Date.now();
    rec.exp = DUR[rec.dur] ? rec.activated + DUR[rec.dur]*1000 : 0;
    await env.LIC.put('k:'+key, JSON.stringify(rec));
  }
  const token=await signToken({key,device,exp:Date.now()+SESSION_MS}, env.TOKEN_SECRET);
  const app=await env.LIC.get('app:current');
  return J({ok:true,token,app:app||'',exp:rec.exp,ver:await env.LIC.get('app:ver')||''});
}

async function handleSession(env,body){
  const {token,device}=body||{};
  const t=await verifyToken(token,env.TOKEN_SECRET);
  if(!t||t.device!==device) return J({ok:false,need:true});
  const {rec,state}=await loadKey(env,t.key);
  if(state!=='active'||rec.device!==device) return J({ok:false,need:true}); // 被删/吊销/到期/换绑 → 失效
  const app=await env.LIC.get('app:current');
  return J({ok:true,app:app||'',exp:rec.exp,ver:await env.LIC.get('app:ver')||''});
}

async function handleAdmin(env,action,body){
  if(action==='gen'){
    const dur=DUR[body.dur]!==undefined?body.dur:'1m';
    const key=randKey(), secret=randSecret();
    const rec={dur,secret,created:Date.now(),device:null,activated:null,exp:null,revoked:false,label:String(body.label||'').slice(0,40)};
    await env.LIC.put('k:'+key, JSON.stringify(rec));
    const issuer='看盘', otpauth=`otpauth://totp/${encodeURIComponent(issuer)}:${encodeURIComponent(rec.label||key)}?secret=${secret}&issuer=${encodeURIComponent(issuer)}&period=30&digits=6`;
    return J({ok:true,key,secret,otpauth,dur,durLabel:DUR_LABEL[dur]});
  }
  if(action==='list'){
    const out=[]; let cursor, done=false;
    while(!done){ const r=await env.LIC.list({prefix:'k:',cursor}); for(const k of r.keys){ const rec=JSON.parse(await env.LIC.get(k.name)); const key=k.name.slice(2);
      let state='unused'; if(rec.revoked)state='revoked'; else if(rec.exp&&Date.now()>rec.exp)state='expired'; else if(rec.device)state='active';
      out.push({key,dur:rec.dur,durLabel:DUR_LABEL[rec.dur],label:rec.label,created:rec.created,activated:rec.activated,exp:rec.exp,device:rec.device?rec.device.slice(0,8):null,state,secret:rec.secret}); }
      cursor=r.cursor; done=r.list_complete; }
    out.sort((a,b)=>b.created-a.created);
    return J({ok:true,keys:out,ver:await env.LIC.get('app:ver')||'',appLen:(await env.LIC.get('app:current')||'').length});
  }
  if(action==='del'){ await env.LIC.delete('k:'+body.key); return J({ok:true}); }
  if(action==='revoke'){ const raw=await env.LIC.get('k:'+body.key); if(raw){const rec=JSON.parse(raw);rec.revoked=!!body.on;await env.LIC.put('k:'+body.key,JSON.stringify(rec));} return J({ok:true}); }
  if(action==='unbind'){ const raw=await env.LIC.get('k:'+body.key); if(raw){const rec=JSON.parse(raw);rec.device=null;rec.activated=null;rec.exp=null;await env.LIC.put('k:'+body.key,JSON.stringify(rec));} return J({ok:true}); }
  if(action==='upload'){ await env.LIC.put('app:current',String(body.app||'')); await env.LIC.put('app:ver',String(body.ver||new Date().toISOString().slice(0,16))); return J({ok:true,len:(body.app||'').length}); }
  return J({ok:false,err:'未知操作'},400);
}

export default {
  async fetch(req,env){
    const url=new URL(req.url), p=url.pathname;
    if(req.method==='OPTIONS') return J({ok:true});
    const readJSON = async () => { try{ return await req.json(); }catch(e){ return {}; } };
    try{
      if(p==='/api/auth'&&req.method==='POST') return handleAuth(env,await readJSON());
      if(p==='/api/session'&&req.method==='POST') return handleSession(env,await readJSON());
      if(p.startsWith('/api/admin/')&&req.method==='POST'){
        if(req.headers.get('x-admin-pass')!==env.ADMIN_PASS) return J({ok:false,err:'管理密码错误'},401);
        return handleAdmin(env,p.slice('/api/admin/'.length),await readJSON());
      }
      if(p==='/admin'||p==='/') return TXT(ADMIN_HTML.replace('__ORIGIN__',url.origin));
      if(p==='/loader'){ return TXT(LOADER_HTML.replace(/__SERVER__/g,url.origin),'text/html;charset=utf-8'); }
      return J({ok:false,err:'not found'},404);
    }catch(e){ return J({ok:false,err:'服务器错误：'+e.message},500); }
  }
};

// 加载器模板：发给最终用户的文件（也可从 /loader 直接下载）。__SERVER__ 会被替换成你的 Worker 网址。
const LOADER_HTML = String.raw`<!DOCTYPE html><html lang="zh"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>看盘</title>
<style>html,body{margin:0;height:100%;background:#0b0e14;color:#e6e8ec;font-family:system-ui,"PingFang SC","Microsoft YaHei",sans-serif}
#lg{position:fixed;inset:0;display:flex;align-items:center;justify-content:center}
.card{width:320px;max-width:86vw;background:#151a23;border:1px solid #232a36;border-radius:16px;padding:26px 24px;box-shadow:0 20px 60px -20px #000}
.card h1{font-size:17px;margin:0 0 4px}.card p{font-size:12.5px;color:#8b93a1;margin:0 0 18px;line-height:1.6}
.card input{width:100%;box-sizing:border-box;background:#0f141c;border:1px solid #2a3340;border-radius:10px;color:#e6e8ec;font-size:15px;padding:11px 12px;margin-bottom:10px;letter-spacing:1px}
.card input:focus{outline:none;border-color:#3b82f6}
.card button{width:100%;background:#3b82f6;color:#fff;border:0;border-radius:10px;padding:12px;font-size:15px;font-weight:600;cursor:pointer}
.card button:disabled{opacity:.6}
.msg{font-size:12.5px;margin-top:10px;min-height:16px}.msg.e{color:#ef5350}.msg.k{color:#8b93a1}
.sp{display:inline-block;width:16px;height:16px;border:2px solid #3b82f6;border-top-color:transparent;border-radius:50%;animation:s .7s linear infinite;vertical-align:-3px}@keyframes s{to{transform:rotate(360deg)}}</style></head>
<body><div id="lg"><div class="card">
<h1>看盘 · 登录</h1><p id="hint">正在连接服务器…</p>
<div id="form" style="display:none">
<input id="key" placeholder="授权密钥 XXXX-XXXX-XXXX-XXXX" autocomplete="off" spellcheck="false">
<input id="code" placeholder="谷歌验证器 6 位验证码" inputmode="numeric" maxlength="6" autocomplete="off">
<button id="go">激活 / 登录</button>
<div class="msg" id="msg"></div></div>
</div></div>
<script>
const SERVER='__SERVER__', LS=localStorage;
function devId(){let d=LS.getItem('wlx-dev');if(!d){d=(crypto.randomUUID?crypto.randomUUID():Date.now()+'-'+Math.random());LS.setItem('wlx-dev',d);}return d;}
function run(app){document.open();document.write(app);document.close();}
async function post(path,body){const r=await fetch(SERVER+path,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(body)});return r.json();}
function showForm(h){document.getElementById('hint').textContent=h;document.getElementById('form').style.display='block';const sk=LS.getItem('wlx-key');if(sk){document.getElementById('key').value=sk;document.getElementById('code').focus();}else document.getElementById('key').focus();}
async function boot(){
  const device=devId(), token=LS.getItem('wlx-token');
  if(token){ try{ const r=await post('/api/session',{token,device}); if(r.ok){run(r.app);return;} }catch(e){ document.getElementById('hint').textContent='无法连接服务器，请检查网络后重试'; return; } }
  showForm('首次使用请输入授权密钥和验证码；之后 72 小时内免验证码。');
}
document.getElementById('go').onclick=async()=>{
  const key=document.getElementById('key').value.trim().toUpperCase(), code=document.getElementById('code').value.trim(), m=document.getElementById('msg'), btn=document.getElementById('go');
  if(!key||!code){m.className='msg e';m.textContent='请填写密钥和验证码';return;}
  btn.disabled=true;m.className='msg k';m.innerHTML='<span class=sp></span> 验证中…';
  try{ const r=await post('/api/auth',{key,device:devId(),code});
    if(r.ok){ LS.setItem('wlx-token',r.token); LS.setItem('wlx-key',key); run(r.app); }
    else { m.className='msg e'; m.textContent=r.err||'登录失败'; btn.disabled=false; }
  }catch(e){ m.className='msg e'; m.textContent='无法连接服务器'; btn.disabled=false; }
};
document.getElementById('code').addEventListener('keydown',e=>{if(e.key==='Enter')document.getElementById('go').click();});
boot();
</script></body></html>`;

// 管理后台（仅你使用，用管理密码进入）。__ORIGIN__ 为本 Worker 网址。
const ADMIN_HTML = String.raw`<!DOCTYPE html><html lang="zh"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>看盘 · 授权管理</title>
<style>:root{color-scheme:dark}body{margin:0;background:#0b0e14;color:#e6e8ec;font-family:system-ui,"PingFang SC","Microsoft YaHei",sans-serif;font-size:14px}
.wrap{max-width:960px;margin:0 auto;padding:18px}
h1{font-size:18px}h2{font-size:14px;color:#8b93a1;margin:22px 0 8px;font-weight:600}
.row{display:flex;gap:8px;flex-wrap:wrap;align-items:center}
input,select,button{background:#151a23;border:1px solid #2a3340;border-radius:9px;color:#e6e8ec;font-size:14px;padding:9px 11px}
button{background:#3b82f6;border-color:#3b82f6;color:#fff;font-weight:600;cursor:pointer}button.gh{background:#151a23;border-color:#2a3340;color:#e6e8ec;font-weight:500}
button:disabled{opacity:.5}
table{width:100%;border-collapse:collapse;margin-top:6px;font-size:12.5px}th,td{text-align:left;padding:7px 8px;border-bottom:1px solid #1c232e}th{color:#8b93a1;font-weight:600}
.tag{font-size:11px;padding:1px 7px;border-radius:6px}.unused{background:#1f2937;color:#9ca3af}.active{background:rgba(38,166,154,.15);color:#26a69a}.expired{background:rgba(239,83,80,.14);color:#ef5350}.revoked{background:rgba(239,83,80,.14);color:#ef5350}
.warn{color:#f0b90b}
.mono{font-family:ui-monospace,Menlo,Consolas,monospace}
.card{background:#151a23;border:1px solid #232a36;border-radius:14px;padding:16px;margin-top:10px}
#qr{background:#fff;padding:10px;border-radius:10px;display:inline-block}
a{color:#3b82f6}.mini{font-size:11.5px;color:#8b93a1}
.del{background:#151a23;border-color:#3a2530;color:#ef5350;padding:4px 9px;font-size:12px}
.act{background:#151a23;border-color:#2a3340;color:#e6e8ec;padding:4px 9px;font-size:12px;font-weight:500}
</style></head><body><div class="wrap">
<h1>看盘 · 授权管理</h1>
<div id="login" class="card"><div class="row"><input id="pass" type="password" placeholder="管理密码" style="flex:1"><button onclick="login()">进入</button></div><div class="mini" id="lmsg" style="margin-top:8px"></div></div>
<div id="panel" style="display:none">
  <h2>生成新密钥</h2>
  <div class="row"><select id="dur"><option value="7d">7 天</option><option value="1m" selected>1 个月</option><option value="3m">3 个月</option><option value="6m">6 个月</option><option value="1y">1 年</option><option value="perm">永久</option></select>
    <input id="label" placeholder="备注（可选，如 客户A）" style="flex:1"><button onclick="gen()">生成密钥</button></div>
  <div id="genOut"></div>

  <h2>应用版本（无感更新：上传新版本，用户下次打开自动生效）</h2>
  <div class="card"><div class="row"><input id="file" type="file" accept=".html,text/html" style="flex:1"><button onclick="upload()">上传为新版本</button></div>
    <div class="mini" id="vinfo" style="margin-top:8px"></div></div>

  <h2>密钥库 <button class="gh" onclick="dl()" style="font-size:12px;padding:5px 10px">下载用户加载器文件</button> <button class="gh" onclick="list()" style="font-size:12px;padding:5px 10px">刷新</button></h2>
  <div id="expireTip"></div>
  <table id="tbl"><thead><tr><th>密钥</th><th>时长</th><th>状态</th><th>到期</th><th>设备</th><th>备注</th><th></th></tr></thead><tbody></tbody></table>
</div>
</div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/qrcodejs/1.0.0/qrcode.min.js"></script>
<script>
const SERVER='__ORIGIN__'; let PASS='';
async function api(action,body){const r=await fetch(SERVER+'/api/admin/'+action,{method:'POST',headers:{'content-type':'application/json','x-admin-pass':PASS},body:JSON.stringify(body||{})});return r.json();}
async function login(){PASS=document.getElementById('pass').value;const r=await api('list');if(r.ok){document.getElementById('login').style.display='none';document.getElementById('panel').style.display='block';render(r);}else document.getElementById('lmsg').textContent=r.err||'失败';}
function fmt(ts){return ts?new Date(ts).toLocaleString('zh-CN',{hour12:false}):'—';}
async function gen(){const dur=document.getElementById('dur').value,label=document.getElementById('label').value;const r=await api('gen',{dur,label});if(!r.ok){alert(r.err);return;}
  const o=document.getElementById('genOut');o.innerHTML='<div class="card"><div class="row" style="align-items:flex-start"><div id="qr"></div><div style="flex:1;min-width:220px"><div class="mini">授权密钥（发给用户）</div><div class="mono" style="font-size:18px;margin:4px 0 12px;user-select:all">'+r.key+'</div><div class="mini">谷歌验证器：扫左侧二维码，或手动输入种子</div><div class="mono" style="font-size:12px;word-break:break-all;user-select:all;margin-top:4px">'+r.secret+'</div><div class="mini" style="margin-top:10px">有效期 '+r.durLabel+'，用户首次输入密钥+验证码激活并绑定设备。</div></div></div></div>';
  document.getElementById('qr').innerHTML='';new QRCode(document.getElementById('qr'),{text:r.otpauth,width:150,height:150});list();}
async function list(){const r=await api('list');if(r.ok)render(r);}
function render(r){
  document.getElementById('vinfo').innerHTML = r.appLen? ('当前版本：'+(r.ver||'—')+'（'+(r.appLen/1024|0)+' KB）') : '<span class=warn>尚未上传应用，请先上传一个 HTML 版本，否则用户登录后打不开。</span>';
  const exp=r.keys.filter(k=>k.state==='expired');
  document.getElementById('expireTip').innerHTML = exp.length? '<div class="card" style="border-color:#3a2530"><span class=warn>⚠ 有 '+exp.length+' 个密钥已到期</span>，建议删除以保持库干净（到期密钥已自动拒绝登录）。</div>':'';
  const tb=document.querySelector('#tbl tbody');tb.innerHTML='';
  r.keys.forEach(k=>{const tr=document.createElement('tr');
    tr.innerHTML='<td class="mono" style="user-select:all">'+k.key+'</td><td>'+k.durLabel+'</td><td><span class="tag '+k.state+'">'+({unused:'未使用',active:'使用中',expired:'已到期',revoked:'已吊销'})[k.state]+'</span></td><td class=mini>'+(k.exp?fmt(k.exp):(k.dur==='perm'?'永久':'—'))+'</td><td class="mini mono">'+(k.device||'—')+'</td><td class=mini>'+(k.label||'')+'</td><td class=row></td>';
    const cell=tr.lastChild;
    const mk=(t,cls,fn)=>{const b=document.createElement('button');b.className=cls;b.textContent=t;b.onclick=fn;cell.appendChild(b);};
    if(k.device) mk('解绑设备','act',async()=>{if(confirm('解绑后该密钥可在新设备重新激活'))await api('unbind',{key:k.key}).then(list);});
    mk(k.state==='revoked'?'恢复':'吊销','act',async()=>{await api('revoke',{key:k.key,on:k.state!=='revoked'}).then(list);});
    mk('删除','del',async()=>{if(confirm('删除后该用户下次联网即失效，不可恢复'))await api('del',{key:k.key}).then(list);});
    tb.appendChild(tr);});
}
async function upload(){const f=document.getElementById('file').files[0];if(!f){alert('请选择 HTML 文件');return;}const app=await f.text();const ver=f.name.replace(/\.html$/i,'')+' · '+new Date().toLocaleString('zh-CN',{hour12:false});const r=await api('upload',{app,ver});if(r.ok){alert('已上传新版本，用户下次打开自动更新');list();}else alert(r.err);}
function dl(){const url=SERVER+'/loader';fetch(url).then(r=>r.text()).then(t=>{const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([t],{type:'text/html'}));a.download='看盘.html';a.click();});}
document.getElementById('pass').addEventListener('keydown',e=>{if(e.key==='Enter')login();});
</script></body></html>`;
