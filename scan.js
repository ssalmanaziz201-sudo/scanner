// Hourly market scanner. Run by GitHub Actions. It never places trades.
const fs = require('fs');
const FOREX = ['XAU/USD','EUR/USD','GBP/USD','USD/JPY','AUD/USD','USD/CAD','USD/CHF','NZD/USD','EUR/JPY','GBP/JPY','EUR/GBP','AUD/JPY','EUR/AUD'];
const STOCKS = ['AAPL','MSFT','NVDA','AMZN','GOOGL','META','TSLA','SPY','QQQ','DIA','IWM'];
const sleep = ms => new Promise(r => setTimeout(r, ms));
const WAIT = +(process.env.WAIT_MS ?? 61000);

/* SECRETS: tolerate common paste mistakes (quotes, "apikey=" prefix, stray spaces or newlines) */
function cleanKey(raw) {
  let k = String(raw || '').trim().replace(/^["']+|["']+$/g, '');
  const m = k.match(/(?:apikey|TD_KEY)\s*[=:]\s*["']?([^&\s"']+)/i);
  if (m) k = m[1];
  if (/^[A-Za-z0-9]+$/.test(k)) return k;
  const hex = k.match(/[0-9a-f]{32}/i);   // Twelve Data keys are 32 hex characters
  return hex ? hex[0] : k.replace(/\s+/g, '');
}
const TD_KEY = cleanKey(process.env.TD_KEY);
// ntfy topic names are letters, digits, - and _ (max 64); anything else makes ntfy answer 404
function cleanTopic(raw) {
  const t = String(raw || '').trim().replace(/^["']+|["']+$/g, '').replace(/[?#].*$/, '').replace(/\/+$/, '').split('/').pop();
  if (t && !/^[-_A-Za-z0-9]{1,64}$/.test(t))
    console.log(`NTFY_TOPIC is not a valid ntfy topic name (letters, digits, - and _ only, up to 64 characters; got ${t.length} characters), notifications skipped`);
  return /^[-_A-Za-z0-9]{1,64}$/.test(t) ? t : '';
}

/* ENGINE: pattern detection on candles {t,o,h,l,c} */
function median(a){const s=[...a].sort((x,y)=>x-y);return s[s.length>>1]||0}
function cleanBars(b){const m=median(b.map(x=>x.h-x.l));return b.filter(x=>x.h-x.l>m*0.12)}
function to4h(b){const out=[];let key=null,cur=null;const stock=b.some(x=>/ \d\d:30/.test(x.t));
  for(const x of b){const day=x.t.slice(0,10),hr=+x.t.slice(11,13);const k=day+'/'+Math.floor((stock?hr-9:hr)/4);
    if(k!==key){key=k;cur={...x};out.push(cur)}else{cur.h=Math.max(cur.h,x.h);cur.l=Math.min(cur.l,x.l);cur.c=x.c}}return out}
function atr(b,n=14){const s=b.slice(-n*4);let v=0,i0=0;for(let i=1;i<s.length;i++){const tr=Math.max(s[i].h-s[i].l,Math.abs(s[i].h-s[i-1].c),Math.abs(s[i].l-s[i-1].c));i0++;v+=(tr-v)/Math.min(i0,n)}return v}
function pivots(b,k=3){const hi=[],lo=[];for(let i=k;i<b.length-k;i++){let H=true,L=true;for(let j=i-k;j<=i+k;j++){if(j===i)continue;if(b[j].h>b[i].h||(j<i&&b[j].h===b[i].h))H=false;if(b[j].l<b[i].l||(j<i&&b[j].l===b[i].l))L=false}
  if(H)hi.push({i,p:b[i].h});if(L)lo.push({i,p:b[i].l})}return{hi,lo}}
function levels(b,a,end){const from=Math.max(0,end-160);const{hi,lo}=pivots(b.slice(from,end),3);const pts=[...hi,...lo].sort((x,y)=>x.p-y.p);const cl=[];
  for(const p of pts){const c=cl[cl.length-1];if(c&&p.p-c.min<=a*0.7){c.sum+=p.p;c.n++;c.first=Math.min(c.first,p.i+from)}else cl.push({min:p.p,sum:p.p,n:1,first:p.i+from})}
  return cl.filter(c=>c.n>=2).map(c=>({p:c.sum/c.n,touches:c.n,first:c.first}))}
function fit(pts){const n=pts.length;let sx=0,sy=0,xx=0,xy=0;for(const q of pts){sx+=q.i;sy+=q.p;xx+=q.i*q.i;xy+=q.i*q.p}const m=(n*xy-sx*sy)/(n*xx-sx*sx);const c=(sy-m*sx)/n;return{m,at:i=>m*i+c}}

function analyze(b,fmt){
  const n=b.length;if(n<50)return{signals:[],levels:[],fib:null,note:'Not enough candles'};
  const a=atr(b),last=b[n-1].c,sig=[],{hi,lo}=pivots(b,3);
  const maxC=i=>Math.max(...b.slice(i).map(x=>x.c)),minC=i=>Math.min(...b.slice(i).map(x=>x.c));

  /* double top / bottom */
  for(const top of[true,false]){const P=top?hi:lo,s=top?1:-1;let found=false;
    for(let y=P.length-1;y>0&&!found;y--){const B=P[y];if(n-1-B.i>25)break;
      for(let x=y-1;x>=0;x--){const A=P[x];const gap=B.i-A.i;if(gap<8)continue;if(gap>60)break;
        if(Math.abs(A.p-B.p)>a*0.6)continue;
        const mid=b.slice(A.i,B.i+1);const neck=top?Math.min(...mid.map(z=>z.l)):Math.max(...mid.map(z=>z.h));
        const edge=top?Math.max(A.p,B.p):Math.min(A.p,B.p);
        if((Math.min(A.p*s,B.p*s)-neck*s)<a*2)continue;
        if(mid.some(z=>(top?z.h:-z.l)>edge*s+a*0.2))continue;
        /* price must arrive at the pattern from the other side */
        const before=b.slice(Math.max(0,A.i-30),A.i);if(!before.length||!before.some(z=>(z.c-neck)*s<0))continue;
        if((top?maxC(B.i):-minC(B.i))>edge*s+a*0.2)continue;
        const after=b.slice(B.i+1);const done=after.some(z=>(z.c-neck)*s<0);
        if(done&&(last-neck)*s>0)continue; if(done&&(neck-last)*s>a*3)continue;
        sig.push({type:'pattern',name:top?'Double top':'Double bottom',bias:top?'bear':'bull',score:done?3:2,
          status:done?'confirmed':'forming',trigger:neck,
          text:(done?`Closed ${top?'below':'above'} the neckline at ${fmt(neck)}.`:`Confirms only on a close ${top?'below':'above'} ${fmt(neck)}.`)+` Fails ${top?'above':'below'} ${fmt(edge)}.`,
          lines:[[A.i,A.p,B.i,B.p],[A.i,neck,n-1,neck]]});found=true;break}}}

  /* head and shoulders */
  for(const top of[true,false]){const P=top?hi:lo,Q=top?lo:hi,s=top?1:-1;
    for(let k=P.length-3;k>=0;k--){const L=P[k],H=P[k+1],R=P[k+2];if(n-1-R.i>20)break;if(R.i-L.i>90)continue;
      if((H.p-L.p)*s<a*0.8||(H.p-R.p)*s<a*0.8||Math.abs(L.p-R.p)>a*1.2)continue;
      const t=(x,y)=>{const m=Q.filter(q=>q.i>x&&q.i<y);return m.sort((u,v)=>(u.p-v.p)*s)[0]};
      const t1=t(L.i,H.i),t2=t(H.i,R.i);if(!t1||!t2||(L.p-t1.p)*s<a||(R.p-t2.p)*s<a||Math.abs(t1.p-t2.p)>a*1.5)continue;
      const nl=i=>t1.p+(t2.p-t1.p)*(i-t1.i)/(t2.i-t1.i);
      const after=b.slice(R.i+1);if(after.some(z=>((z.c-H.p)*s>0)))continue;
      const done=after.some((z,j)=>(z.c-nl(R.i+1+j))*s<0);
      if(done&&((last-nl(n-1))*s>0||(nl(n-1)-last)*s>a*3))continue;
      sig.push({type:'pattern',name:top?'Head and shoulders':'Inverse head and shoulders',bias:top?'bear':'bull',score:done?3:2,status:done?'confirmed':'forming',trigger:nl(n-1),
        text:(done?`Broke the neckline (now ${fmt(nl(n-1))}).`:`Confirms only on a close ${top?'below':'above'} ${fmt(nl(n-1))}.`)+` Fails ${top?'above':'below'} ${fmt(H.p)}.`,
        lines:[[L.i,L.p,H.i,H.p],[H.i,H.p,R.i,R.p],[t1.i,t1.p,n-1,nl(n-1)]]});break}}

  /* triangles, wedges, channels */
  for(const win of[45,70]){const from=n-win;if(from<0)continue;
    const H=hi.filter(q=>q.i>=from).slice(-4),L=lo.filter(q=>q.i>=from).slice(-4);
    if(H.length<2||L.length<2||H.length+L.length<5)continue;
    const u=fit(H),d=fit(L);
    if(H.some(q=>Math.abs(q.p-u.at(q.i))>a*0.55)||L.some(q=>Math.abs(q.p-d.at(q.i))>a*0.55))continue;
    const start=Math.min(H[0].i,L[0].i),end=Math.max(H[H.length-1].i,L[L.length-1].i);
    if(end-start<18)continue;
    let out=0;for(let i=start;i<=end;i++)if(b[i].c>u.at(i)+a*0.4||b[i].c<d.at(i)-a*0.4)out++;if(out>1)continue;
    const w0=u.at(start)-d.at(start),w1=u.at(n-1)-d.at(n-1);if(w0<a*2||w1<=a*0.3)continue;
    const mu=u.m/a,md=d.m/a,flat=0.035,conv=w1<w0*0.75;
    let name=null,bias='neutral';
    if(conv&&Math.abs(mu)<flat&&md>flat){name='Ascending triangle';bias='bull'}
    else if(conv&&Math.abs(md)<flat&&mu<-flat){name='Descending triangle';bias='bear'}
    else if(conv&&mu<-flat&&md>flat)name='Symmetrical triangle';
    else if(conv&&mu>flat&&md>flat){name='Rising wedge';bias='bear'}
    else if(conv&&mu<-flat&&md<-flat){name='Falling wedge';bias='bull'}
    else if(!conv&&w1<w0*1.25&&Math.abs(mu)>=flat&&mu*md>0){name=mu>0?'Rising channel':'Falling channel'}
    else if(!conv&&w1<w0*1.25&&Math.abs(mu)<flat&&Math.abs(md)<flat)name='Sideways range';
    if(!name)continue;
    const up=u.at(n-1),dn=d.at(n-1);let status='forming',text=`Price is between ${fmt(dn)} and ${fmt(up)}. Watch for a close outside.`,score=2;
    if(last>up+a*0.15){if(last>up+a*3)continue;status='broke up';bias='bull';score=3;text=`Closed above the upper line (${fmt(up)}).`}
    else if(last<dn-a*0.15){if(last<dn-a*3)continue;status='broke down';bias='bear';score=3;text=`Closed below the lower line (${fmt(dn)}).`}
    sig.push({type:'pattern',name,bias,status,score,text,trigger:bias==='bull'?up:bias==='bear'?dn:undefined,lines:[[start,u.at(start),n-1,up],[start,d.at(start),n-1,dn]]});break}

  /* breakouts: a close through a level or the 20-candle range, within the last 3 candles */
  const lv=levels(b,a,n-3);
  let br=null;
  for(let i=n-3;i<n;i++){const prev=b[i-1].c,c=b[i].c;
    for(const l of lv){const up=prev<=l.p+a*0.1&&c>l.p+a*0.1&&last>l.p,dn=prev>=l.p-a*0.1&&c<l.p-a*0.1&&last<l.p;
      if((up||dn)&&(!br||l.touches>br.touches))br={up,p:l.p,touches:l.touches,ago:n-1-i}}}
  if(!br)for(let i=n-3;i<n;i++){const w=b.slice(i-20,i),H=Math.max(...w.map(z=>z.h)),L=Math.min(...w.map(z=>z.l));
    if(b[i].c>H&&last>H)br={up:true,p:H,range:1,ago:n-1-i};else if(b[i].c<L&&last<L)br={up:false,p:L,range:1,ago:n-1-i}}
  if(br)sig.push({type:'breakout',name:br.up?'Breakout up':'Breakdown',bias:br.up?'bull':'bear',score:3,trigger:br.p,status:br.ago?`${br.ago} candle${br.ago>1?'s':''} ago`:'latest candle',
    text:`Closed ${br.up?'above':'below'} ${br.range?'the 20-candle '+(br.up?'high':'low'):'a level touched '+br.touches+' times'} at ${fmt(br.p)}.${br.ago?'':' The candle may still be open.'}`,
    lines:[[n-25,br.p,n-1,br.p]]});

  /* support and resistance */
  const all=levels(b,a,n);
  const res=all.filter(l=>l.p>last).sort((x,y)=>x.p-y.p).slice(0,2),sup=all.filter(l=>l.p<=last).sort((x,y)=>y.p-x.p).slice(0,2);
  const shown=[...res.map(l=>({...l,kind:'R'})),...sup.map(l=>({...l,kind:'S'}))];
  for(const l of[res[0],sup[0]]){if(l&&Math.abs(l.p-last)<=a*0.6){const isR=l===res[0];
    sig.push({type:'level',name:isR?'At resistance':'At support',bias:isR?'bear':'bull',score:1,status:`${l.touches} touches`,text:`Price is close to ${fmt(l.p)}.`,lines:[]})}}

  /* fibonacci retracement of the biggest recent swing */
  let fib=null;{const from=Math.max(0,n-100);let iH=from,iL=from;for(let i=from;i<n;i++){if(b[i].h>b[iH].h)iH=i;if(b[i].l<b[iL].l)iL=i}
    const H=b[iH].h,L=b[iL].l,up=iH>iL;if(H-L>a*5){const lvl=[0,.382,.5,.618,1].map(r=>({r,p:up?H-(H-L)*r:L+(H-L)*r}));
      fib={up,levels:lvl,i0:Math.min(iH,iL)};
      const end=Math.max(iH,iL);
      const near=lvl.slice(1,4).sort((x,y)=>Math.abs(x.p-last)-Math.abs(y.p-last))[0];
      if(end<n-4&&Math.abs(near.p-last)<=a*0.4)sig.push({type:'fib',name:`Fibonacci ${(near.r*100).toFixed(1)}%`,bias:up?'bull':'bear',score:1,status:up?'pullback in rise':'bounce in fall',
        text:`Price is near ${fmt(near.p)}, a common ${up?'support':'resistance'} zone after the move from ${fmt(up?L:H)} to ${fmt(up?H:L)}.`,lines:[]})}}
  /* a flat triangle side is not also a double top or bottom */
  const has=k=>sig.some(x=>x.name===k);
  const drop=new Set([has('Ascending triangle')&&'Double top',has('Descending triangle')&&'Double bottom',has('Sideways range')&&'Double top',has('Sideways range')&&'Double bottom']);
  for(let i=sig.length-1;i>=0;i--)if(drop.has(sig[i].name))sig.splice(i,1);
  /* entry, stop (1 ATR beyond the broken line) and target (2 x risk) */
  for(const x of sig){if((x.type!=='pattern'&&x.type!=='breakout')||x.bias==='neutral'||x.trigger===undefined)continue;
    const d=x.bias==='bull'?1:-1,done=x.status!=='forming';
    if(done&&(last-x.trigger)*d>a*1.5){x.late=true;continue}
    const entry=done?last:x.trigger,sl=x.trigger-d*a;if((entry-sl)*d<a*0.5)continue;
    x.plan={side:d>0?'Buy':'Sell',pending:!done,entry,sl,tp:entry+d*2*Math.abs(entry-sl)}}
  sig.sort((x,y)=>y.score-x.score);
  return{signals:sig,levels:shown,fib,atr:a}
}

// --- scanning ---
const fmtFor = s => v => v.toFixed(/JPY/.test(s) ? 3 : v < 10 ? 5 : 2);
// current New York wall-clock time as a number of milliseconds
function nyNow() {
  const p = Object.fromEntries(new Intl.DateTimeFormat('en-US', {timeZone:'America/New_York', hourCycle:'h23', year:'numeric', month:'2-digit', day:'2-digit', hour:'2-digit', minute:'2-digit'}).formatToParts(new Date()).map(x => [x.type, x.value]));
  return Date.UTC(+p.year, p.month - 1, +p.day, +p.hour, +p.minute);
}
const ms = t => Date.parse(t.replace(' ', 'T') + 'Z');
function end4h(t, stock) {
  const day = ms(t.slice(0, 10) + ' 00:00:00'), h = +t.slice(11, 13);
  if (stock) return day + (h < 13 ? 13.5 : 16) * 36e5;
  return day + (Math.floor(h / 4) + 1) * 4 * 36e5;
}
async function candles(sym) {
  const url = 'https://api.twelvedata.com/time_series?interval=1h&outputsize=600&timezone=America/New_York&symbol=' + encodeURIComponent(sym) + '&apikey=' + encodeURIComponent(TD_KEY);
  const j = await (await fetch(url)).json();
  if (!j.values) {
    const err = new Error(j.message || 'no data');
    err.auth = j.code === 401 || /apikey/i.test(j.message || '');
    throw err;
  }
  return j.values.map(v => ({t:v.datetime, o:+v.open, h:+v.high, l:+v.low, c:+v.close})).reverse();
}
function read(file, fallback) { try { return JSON.parse(fs.readFileSync(file, 'utf8')); } catch (e) { return fallback; } }

async function main() {
  if (!TD_KEY) throw new Error('The TD_KEY secret is missing or empty (or only spaces). Set it in Settings > Secrets and variables > Actions.');
  console.log(`TD_KEY: ${TD_KEY.length} characters, ${/^[0-9a-f]{32}$/i.test(TD_KEY) ? 'looks like a valid Twelve Data key' : 'does NOT look like a 32-character Twelve Data key'}`);
  const now = nyNow(), d = new Date(now), hour = d.getUTCHours() + d.getUTCMinutes() / 60, weekday = d.getUTCDay() % 6 !== 0;
  const stocksOpen = weekday && hour >= 10.5 && hour <= 18;
  const state = read('state.json', {sent:{}, data:{}});
  const manual = process.env.GITHUB_EVENT_NAME === 'workflow_dispatch';
  if (process.env.SITE_URL) try { state.data = (await (await fetch(process.env.SITE_URL + 'data.json?' + Date.now())).json()).data || {}; } catch (e) {}
  const list = [...FOREX, ...(stocksOpen || manual || STOCKS.some(s => !state.data[s]) ? STOCKS : [])];
  const fresh = [], errors = [];
  let fatal = null;
  for (let i = 0; i < list.length; i++) {
    if (i && i % 8 === 0) await sleep(WAIT);   // free data plan: 8 per minute
    const sym = list[i], f = fmtFor(sym);
    try {
      const all = await candles(sym), stock = STOCKS.includes(sym);
      const h1 = cleanBars(all.filter(x => ms(x.t) + 36e5 <= now || (stock && x.t.slice(11,16) === '15:30' && ms(x.t) + 18e5 <= now)));
      const h4 = to4h(h1);
      while (h4.length && end4h(h4[h4.length-1].t, stock) > now) h4.pop();
      const entry = {};
      for (const [tf, bars, hours] of [['1h', h1, 1], ['4h', h4, 4]]) {
        if (!bars.length) continue;
        const r = analyze(bars, f), from = Math.max(0, bars.length - 90);
        for (const s of r.signals) s.lines = s.lines.map(([a,pa,b,pb]) => [a-from, pa, b-from, pb]);
        entry[tf] = {bars: bars.slice(from), signals: r.signals, levels: r.levels, fib: r.fib};
        const last = bars[bars.length-1], recent = now - ms(last.t) < (hours * 2 + 1) * 36e5;
        // notify chart patterns only, on the candle where they first confirm
        const before = new Set(analyze(bars.slice(0, -1), f).signals.filter(x => x.plan && !x.plan.pending).map(x => x.name));
        for (const s of r.signals) {
          if (!recent || s.type !== 'pattern' || !s.plan || s.plan.pending || before.has(s.name)) continue;
          const key = [sym, tf, s.plan.side].join('|');
          if (state.sent[key] && ms(last.t) - state.sent[key] < 6 * hours * 36e5) continue;
          state.sent[key] = ms(last.t);
          fresh.push(`${s.plan.side.toUpperCase()} ${sym} ${tf} - ${s.name}\nEntry ${f(s.plan.entry)}  SL ${f(s.plan.sl)}  TP ${f(s.plan.tp)}`);
        }
      }
      state.data[sym] = entry;
    } catch (e) {
      errors.push(sym + ': ' + e.message);
      // a rejected key fails every symbol: stop now instead of waiting out the rate limit
      if (e.auth) { fatal = e.message; break; }
    }
  }
  if (!fatal) console.log(`${list.length - errors.length}/${list.length} scanned, ${fresh.length} new alerts`);
  errors.forEach(e => console.log(e));

  const topic = cleanTopic(process.env.NTFY_TOPIC);   // accepts a pasted link too
  async function push(title, text) {
    if (!topic) return console.log('No valid NTFY_TOPIC secret, notification skipped');
    const r = await fetch('https://ntfy.sh/' + encodeURIComponent(topic), {method:'POST', headers:{Title:title, Priority:'high'}, body:text});
    if (!r.ok) console.log('Notification failed: ' + r.status + ' ' + (await r.text().catch(() => '')).slice(0, 200));
  }
  if (fatal) {
    console.log('Twelve Data rejected the API key. Fix the TD_KEY secret (Settings > Secrets and variables > Actions) and re-run. Stopped early.');
    await push('Scanner failed', 'Twelve Data rejected the API key. Update the TD_KEY secret in the scanner repository.');
    process.exit(1);
  }
  for (let i = 0; i < fresh.length; i += 8) await push(`${fresh.length} new signal(s)`, fresh.slice(i, i + 8).join('\n\n'));
  if (errors.length === list.length) await push('Scanner failed', errors[0]);
  else if (manual && !fresh.length) await push('Scanner is working', `${list.length - errors.length} instruments checked, no new signals.`);

  // keep candles out of git: only the alert memory is committed
  fs.writeFileSync('state.json', JSON.stringify({day: new Date().toISOString().slice(0,10), sent: state.sent, data: {}}));
  fs.mkdirSync('site', {recursive: true});
  fs.copyFileSync('index.html', 'site/index.html');
  fs.writeFileSync('site/data.json', JSON.stringify({at: Date.now(), errors, data: state.data}));
  fs.writeFileSync('site/icon.png', Buffer.from('iVBORw0KGgoAAAANSUhEUgAAAgAAAAIACAIAAAB7GkOtAAAKG0lEQVR42u3dsQ3AIAxFQepsQJ3RwnhsxhJZwBKtwXdigh/Jr0zrAJTUTAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAIAEDkme/2WUkAAAFAAAABQAAAAUAAAAFAAAABQAAAAUAAAAFAAAABQAAAAUAAAAFAAAABQAAAAUAAAAFAAAABQAAAAUAAAAFAAAABEAAAARAAAAEQAAABEABAAARAAAABEAABAARAAAQAEAAEABAABAAQAAQAEAAEABAABAAQAAQAEAAEABAABAAQAAQAEAAEABAABAAQAAQAEAAEABAABAAQAAQAEAAEABAABADq3ev8z3cUAEAAEABAABAAQAAQAEAAEABAABAAEAABQABAAAQAAQABEAAEAARAABAAEAABEABAAARAAAABEAABAARAAAQAEAABEABAAARAAODC4ygAAiAAIAACIAACAAIgAAIgACAAAiAAAgACIAACIAAgAAIgAAIAAiAAAiAAIAACIAACAAIgAAIgACAAAiAAAgACIAACIAAgAAIgAAIAAiAACAAIgAAgACAAAoAAgAAIAAIAAiAACAAIgAAgACAAAoAAgAAIAAKAAAiAACAACIAACAACgAAIgAAIAAiAAAiAAIAACIAACAAIgAAIgACAAAiAAAgACIAACIAAgAAIgAAIAAiAAAiAAIAACIAACAAIgAAIgACAAAiAAAgACIAACIAAgAAIgAAIAAiAAAiAAIAACAACAAIgAAgACIAAIAAgAAKAAFD6XjtnAoAAIADOmQAgAAiAAFgMAUAABMBiCAACIAAWQwAQAAGwmACYAAEQAAEQABAAARAAAQABEAABEAAQAAEQAAEAARAAARAAcMsEQAAEANwyARAAAQC3TAAEQADALRMAARAAEACjCYAAgAAYTQAEAATAaAIgACAARhMAAQABMJoACAACIAACgAAQWuPbPgEQAIshAAIgAAJgMQRAAARAACyGAAiAAAiAAAgAAiAAAiAAAoAACIAACIAAIAACIAACIAAIgAAIgAAIAALglgmAAAgAAuCWCYAACAAC4JYJgAAIAALglgmAAAgAAiAARhMAAUAABMBoAiAACIAAGE0ABAABEACjCYAAIAACYDQBEAAEQAAEAAFAAJwzAUAAEADnTAAQAATAORMABEAABMA5EwAEQAAEQAAshgAIgAAIgMUQAAEQAAGwGAIgAAIgABZDAARAAATAYgKAAAiAAAiAACAAAiAAAiAACIAACIAACAACIAACIAACgAC4ZQIgAAKAALhlAiAAAoAAuGUCIAACgAC4ZQIgAAKAALhlAiAAAoAACIDRBEAAEAABMJoACAACIABGEwABQAAEwGgCIAAIgAAIAAJQ717nf26ZAAiAACAAbpkACIAAIABumQAIgAAgAG6ZAAiAACAAbpkACIAAIAACYDQBEAABEAABMJoACIAACIAAGE0ABEAABEAAjCYAAiAAAiAARnMuBEAABEAABAABEAABcM4EAAEQAAFwzgQAARAAAXDOBAABEAABcM4EAAEQAAEQAIshAAIgAAJgMQRAAARAACyGAAiAAAiAxRAAARAAARAAAUAABEAABEAAEAABEAABEAAEQAAEQAAEAAEQAAEQAAFAANwyARAAAUAA3LLLz5l7LQAIgAAIgAAIAAIgAAIgAAKAAAiAAAiAACAAAiAACAACIAACgAAgAAIgAAgAAiAAAoAACIAACIAAIAACIAACIAAIgAAIgAAIAAIgAAIgAAKAAAiAAAiAACAAAiAAAiAACIAACIAACAACIAACIAACgAAIgAAIgAAgAAIgAAIgAAiAAAiAAAgAAiAAAiAAAoAACIAACIAACIAJBEAABEAABAABEAABEAABQAAEQAAEQAAQAAEQAAEQAARAAARAAAQAARAAARAAAUAABEAAEAAEQAAEAAFAAARAABAABEAABAABEAABEAABQAAEQAAEQAAQAAEQAAEQAARAAARAAAQAARAAARAAAUAABEAABAAEQAAEQABAAARAAAQABEAABEAAQAAEQAAEAARAAARAAEAABEAABAAEQAAEQABAAARAAAQAAUAABEAAEAAEQAAEAAFAAARAABAABEAABAABQAAEQAAQAARAAAQAAUAABEAAEAAEoJ/7bxP3GgFAAAQABAABEAAQAARAAEAAEAABAAFAAAQABAABEAAQAARAAEAAEAABAAEQAAEQABAAARAAAQABEAABEAAQAAEQAAEAARAAARAAEAABEAABAAEQAAEQABAAARAAAQABEAABEAAQAAEQAAEAARAAARAAEAABEAABAAEQAAEQABAAARAAAUAAEAABEAAEAAEQABAABEAAQAAQAAEAAUAABAAEAAEQABAABEAAQAAQAAEAAUAABAAEQAAEQABAAARAAAQABEAABEAAQAAEQAAEAARAAAQAEAABEABAAARAAAABEAABAARAAAQAEAABEABAAARAAAABEAABAARAAAQAEAABEAAQAARAAEAAEAABAAFAAAQABAABEAAQAAQAEAAEABAABAAQAAQAEAAEABAABAAQAAEQAEAABEAAAAEQAAEABEAABAAQAAEQAEAABEAAAAEQAAEABEAABAAQAAEQAEAABEAAAAEQAAEABEAABAAQAAEQAEAABEAAQAAQAAEAAUAABAAEAAEQABAABEAAQAAQAEAAEABAAMhYFCsBAiAAAAIgAAACIACAACAAgAAgAIAAIACAACAAgAAgAIAAIACAACAAgAAgAIAAIACAACAAgAAgAIAAIACAACAAgAAgAIAAIACAACAAgAAgAIAACIAAAAIgAAIACIAACAAgAAIAIAACACAAAgAIAAIACAACAAgAAgAIAAIACAACAAgAAgAIAAIACAACAAgAAgAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAIAgAAAIAAACAAAAgCAAAAgAAAc5gd5JD3gFx1OCgAAAABJRU5ErkJggg==', 'base64'));
  fs.writeFileSync('site/manifest.json', JSON.stringify({name:'Pattern Scanner', short_name:'Scanner', start_url:'./', display:'standalone', background_color:'#0b0b0b', theme_color:'#0b0b0b', icons:[{src:'icon.png', sizes:'512x512', type:'image/png'}]}));
  if (errors.length === list.length) process.exit(1);
}
main().catch(e => { console.error(e.message); process.exit(1); });
