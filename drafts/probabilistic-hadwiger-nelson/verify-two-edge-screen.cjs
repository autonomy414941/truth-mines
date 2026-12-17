'use strict';
const fs = require('node:fs');
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const dir = process.argv[2];
if (!dir) throw Error('Usage: node verify-two-edge-screen.cjs /path/to/CNP-SAT');
const sources = [
  [510, 2504, 3183, 9, 'f615440819dc266c0f928d5439602548a7f1fd2b', '0a2e3822db778afa4f14b3971ff2e32827670cca'],
  [517, 2579, 3385, 9, '05f8e6476a47ddffa14d9edf2edefa23f3c10ada', 'fb3bcdc40f10ce1e0e70ac4b9e2e7037ae6c56ee'],
  [529, 2670, 3593, 10, '9804e0be56b7eb46049bf88382ea3446f350497a', 'beddfa3a515ce3b52b171860d4a85002dbfc53e6'],
  [553, 2722, 3526, 8, '615022a14eb7691020f331a6061028f6e3ff5dba', '3686469b7ddc4661127205e6c47cfc7bd7c271ec'],
];
function load(path, sha) {
  const b = fs.readFileSync(dir+'/'+path);
  const got = crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
  assert.equal(got, sha, path);
  return b.toString('utf8');
}

// Exact finite-field screen: a genuine unit edge must give residue length 1.
// All products are below 2^53, so Number integer arithmetic is exact.
const p=2000029,roots=[[3,672750],[5,79888],[11,38523]];
function mod(x){return (x%p+p)%p;}
function pow(a,n){let b=1;while(n){if(n%2)b=mod(b*a);a=mod(a*a);n=Math.floor(n/2);}return b;}
function inv(a){if(!mod(a))throw Error('denominator');return pow(mod(a),p-2);}
function surd(token){let [n,d=1]=token.slice(5,-1).split('/').map(Number),a=n*d,b=1;for(let [q,r] of roots)while(a%q===0){a/=q;b=mod(b*r);}if(a!==1)throw Error(token);return mod(b*inv(d));}
function parse(s){s=s.replace(/\s/g,'');let t=s.match(/Sqrt\[\d+(?:\/\d+)?\]|\d+|[()+\-*/]/g)||[],i=0;if(t.join('')!==s)throw Error(s);
function atom(){let q=t[i++];if(q==='('){let a=expr();if(t[i++]!==')')throw Error(s);return a;}if(q==='-')return mod(-atom());if(q==='+')return atom();if(q&&q.startsWith('Sqrt'))return surd(q);if(q&&/^\d+$/.test(q))return mod(Number(q));throw Error(s);}
function term(){let a=atom();while(t[i]==='*'||t[i]==='/'){let op=t[i++],b=atom();a=mod(a*(op==='*'?b:inv(b)));}return a;}
function expr(){let a=term();while(t[i]==='+'||t[i]==='-'){let op=t[i++],b=term();a=mod(a+(op==='+'?b:-b));}return a;}let v=expr();if(i!==t.length)throw Error(s);return v;}
function points(s){return [...s.matchAll(/\{([^,{}]+),([^,{}]+)\}/g)].map(m=>[parse(m[1]),parse(m[2])]);}
function candidate(a,b){let x=a[0]-b[0],y=a[1]-b[1];return mod(x*x+y*y)===1;}

assert(p*p*2 < Number.MAX_SAFE_INTEGER);
for (let j=2;j*j<=p;j++) assert.notEqual(p%j,0);
for (const [a,r] of roots) assert.equal(mod(r*r),a);

// Deterministic search proposes witnesses only. All witnesses are checked.
function mc(adj,k,tries,steps,seed,attempt){let n=adj.length;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32};for(let trial=0;trial<tries;trial++){let c=attempt?Uint8Array.from(attempt):Uint8Array.from({length:n},()=>Math.floor(k*rnd())),lock=new Int32Array(n*k),cnt=new Int16Array(n*k);for(let i=0;i<n;i++)for(let j of adj[i])cnt[i*k+c[j]]++;let obj=0;for(let i=0;i<n;i++)obj+=cnt[i*k+c[i]];obj/=2;let best=obj;for(let t=1;t<=steps&&obj;t++){let delta=100,sel=-1,newc=-1,tie=0;for(let i=0;i<n;i++){let cc=c[i],q=cnt[i*k+cc];if(!q)continue;for(let j=0;j<k;j++)if(j!==cc){let d=cnt[i*k+j]-q;if(lock[i*k+j]>t&&obj+d>=best)continue;if(d<delta){delta=d;tie=0}if(d===delta&&rnd()<1/++tie){sel=i;newc=j}}}if(sel<0)break;let old=c[sel];for(let j of adj[sel]){cnt[j*k+old]--;cnt[j*k+newc]++;}lock[sel*k+old]=t+3+Math.floor(rnd()*10)+Math.floor(.6*obj);c[sel]=newc;obj+=delta;best=Math.min(best,obj);}if(obj===0){if(adj.some((s,i)=>s.some(j=>c[i]===c[j])))throw Error("solver");return Array.from(c);}if(attempt)attempt=null;}return null}
function proper(adj, c, k) {
  assert(c && c.length===adj.length && c.every(x=>Number.isInteger(x)&&0<=x&&x<k));
  assert(!adj.some((s,i)=>s.some(j=>c[i]===c[j])));
}
for (const [n, edgeCount, rhombusCount, sampleCount, edgeSha, pointSha] of sources) {
  const lines=load('edge/'+n+'.edge',edgeSha).trim().split(/\r?\n/);
  assert.deepEqual(lines[0].trim().split(/\s+/),['p','edge',String(n),String(edgeCount)]);
  const sets=Array.from({length:n},()=>new Set());
  assert.equal(lines.length,edgeCount+1);
  for (const line of lines.slice(1)) {
    const [e,u,v]=line.trim().split(/\s+/); assert.equal(e,'e');
    const a=Number(u)-1,b=Number(v)-1;
    assert(Number.isInteger(a)&&Number.isInteger(b)&&0<=a&&a<b&&b<n&&!sets[a].has(b));
    sets[a].add(b);sets[b].add(a);
  }
  const v=points(load('vtx/'+n+'.vtx',pointSha));
  assert.equal(v.length,n);
  assert.equal(new Set(v.map(z=>z.join(','))).size,n);
  const issue=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
    assert.equal(candidate(v[i],v[j]),sets[i].has(j));
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(!sets[a].has(b)){
    const common=[...sets[a]].filter(c=>sets[b].has(c));
    for(let i=0;i<common.length;i++)for(let j=i+1;j<common.length;j++){
      const c=common[i],d=common[j];
      if(a<Math.min(c,d)&&!sets[c].has(d))issue.push([a,b,c,d]);
    }
  }
  assert.equal(issue.length,rhombusCount);
  const adj=sets.map(s=>[...s]);
  proper(adj,mc(adj,5,15,100000,942+n),5);
  let left=issue, used=0;
  for(let t=1;t<=20&&left.length;t++){
    const cols=mc(adj,6,1,15000,t*53+n);
    if(!cols)continue;
    proper(adj,cols,6);
    ++used;
    left=left.filter(([a,b,c,d])=>cols[a]===cols[b]||cols[c]===cols[d]);
  }
  assert.equal(used,sampleCount);
  assert.equal(left.length,0);
  console.log(n+' vertices: '+rhombusCount+' diagonal pairs certified with '+used+' six-colourings.');
}
