import assert from 'node:assert/strict';
import { graph,moves,init,synth } from './verify-relative-cone-sat.mjs';
import {T,props} from './verify-solid-torus-rotation-calibration.mjs';
function pgraph(F,n){const L=Array.from({length:n},()=>[]),B=Array.from({length:n},()=>[]);for(const [key,Q]of F){if(Q.length===2){const [a,b]=Q.map(x=>x[0]);L[a].push(b);L[b].push(a);}else{B[Q[0][0]].push(key);}}return {L,B};}
function solve(P) {
  let truncated=false;
  const n=P.L.length,E=new Map();
  const k=x=>[...x].sort((a,b)=>a-b).join(',');
for(let u=0;u<n;u++)for(const v of P.L[u])if(u<v)E.set(k([u,v]),E.size);
const bit=(u,v)=>1n<<BigInt(E.get(k([u,v]))), basis=[];
function red(x,ins=false){let free=0n;while(x){const j=x.toString(2).length-1;if(!basis[j]){if(ins){basis[j]=x;return x;}const b=1n<<BigInt(j);free^=b;x^=b;}else x^=basis[j];}return free;}
const cnt=Array(8).fill(0);
for(let s=0;s<n;s++)(function run(path,mask){const u=path.at(-1);if(path.length>=3&&P.L[u].includes(s)){if(path[1]<u){cnt[path.length]++;if(path.length<=6||P.L.some((qq,x)=>!path.includes(x)&&qq.filter(v=>path.includes(v)).length>=2))red(mask^bit(u,s),true);}return;}if(path.length===7)return;for(const v of P.L[u])if(v>s&&!path.includes(v)&&!path.slice(1,-1).some(w=>P.L[w].includes(v)))run([...path,v],mask^bit(u,v));})([s],0n);
const ports=P.B.flatMap((xs,i)=>xs.map(x=>[x,i]));
function geod(a,b){let q=[a],prev=new Map([[a,null]]);for(let i=0;i<q.length;i++)for(const v of P.L[q[i]])if(!prev.has(v)){q.push(v);prev.set(v,q[i]);}let mask=0n,d=0;for(let v=b;prev.get(v)!==null;v=prev.get(v)){d++;mask^=bit(v,prev.get(v));}return {mask,d};}
const comparisons=[];
function label(x,s,t){return red(x^geod(0,s).mask^geod(0,t).mask);}
function forced(e,s,t){const ok=i=>!P.B[i].length||e.every(x=>P.B[i].some(f=>f.split(',').includes(x)));let v=0,found=0,terms=0,amb=null, paths=[];function dfs(a,mask,path){if(terms>4000){truncated=true;return};terms++;if(a===t){found++;const r=red(mask^geod(s,t).mask);if(r){v++;amb??=path;}paths.push({path, label:label(mask,s,t)});return;}for(const z of P.L[a])if(ok(z)&&!path.includes(z)&&!path.slice(0,-1).some(w=>P.L[w].includes(z)))dfs(z,mask^bit(a,z),[...path,z]);}dfs(s,0n,[s]);return {found,v,terms,amb,paths};}
for(let i=0;i<ports.length;i++)for(let j=0;j<i;j++){const [a,s]=ports[i],[b,t]=ports[j];const e=a.split(',').filter(x=>b.split(',').includes(x));if(e.length!==2)continue;
 comparisons.push({edge:e.join(','),forced:forced(e,s,t)});
}
if(truncated)return {verdict:'cap'};
//console.log(JSON.stringify({n, edges:E.size, cycleRank:E.size-n+1,shortCycles:cnt,shortRank:basis.filter(Boolean).length,comparisons}));
const tris=ports.map(([f])=>f.split(','));
const ev=comparisons.map(x=>x.edge.split(','));
function valid(lbl){return Array.from({length:7},(_,i)=>ev.reduce((s,e,j)=>s^(e.includes(String(i))?lbl[j]:0),0)).every(x=>x===0);}
const A=tris.map(()=>[]);ev.forEach((e,j)=>{let [s,t]=tris.map((x,i)=>e.every(a=>x.includes(a))?i:-1).filter(i=>i>=0);A[s].push([t,j]);A[t].push([s,j]);});
function classKey(l){const p=Array(14).fill(null),q=[0];p[0]=0;for(let i=0;i<q.length;i++)for(const [j,e]of A[q[i]])if(p[j]===null){p[j]=p[q[i]]^l[e];q.push(j);}return ev.map((vs,e)=>{const [s,t]=tris.map((x,i)=>vs.every(a=>x.includes(a))?i:-1).filter(i=>i>=0);return l[e]^p[s]^p[t];}).join('');}

const D=comparisons.map(x=>x.forced.paths);
const fset=new Set(tris.map(k));
function compatible(i,u,j,v){const a=ev[i],b=ev[j],common=[...new Set([...a,...b])],O=u.path.filter(x=>v.path.includes(x));
 if(common.length===4)return O.every(t=>P.B[t].length===2&&common.every(x=>P.B[t].some(f=>f.split(',').includes(x))));
 if(fset.has(k(common)))return O.length===1 && P.B[O[0]].includes(k(common));
 return O.length<=1 || O.length===2&&P.L[O[0]].includes(O[1]);}
const rank=E.size-n+1-basis.filter(Boolean).length;
let arc=0;
for(let changed=true;changed;){changed=false;for(let i=0;i<D.length;i++){const d=D[i].filter(u=>D.every((Q,j)=>j===i||Q.some(v=>compatible(i,u,j,v))));if(d.length<D[i].length){arc+=D[i].length-d.length;changed=true;D[i]=d;}}}
let seen=0,contained=0,classes=new Map();
const coord=[]; for(let u=0;u<n;u++)for(const v of P.L[u])if(u<v){let r=label(bit(u,v),u,v);while(r){const j=r.toString(2).length-1;if(coord[j])r^=coord[j];else{coord[j]=r;break;}}} const residual=coord.reduce((a,b,i)=>a|(1n<<BigInt(i)),0n); if(coord.filter(Boolean).length!==rank)throw Error('rank');
if(masksTooBig())return {verdict:'rank-cap'};
function masksTooBig(){return rank>6;}
const masks=Array.from({length:E.size},(_,i)=>1n<<BigInt(i)).filter(m=>m&residual);
const parity=v=>v.toString(2).split('1').length-1&1;
function csp(dom,L){if(++seen>15000)return;if(!dom.length){
contained++;
for(let w=1;w<(1<<masks.length);w++){const m=masks.reduce((x,y,i)=>x^((w>>i&1)?y:0n),0n);
const labels=L.map(x=>parity(x&m));if(valid(labels)){const c=classKey(labels);classes.set(c,(classes.get(c)||0)+1);}}
return;}
 dom.sort((x,y)=>x.Q.length-y.Q.length);
 const {i,Q}=dom[0],R=dom.slice(1);
 for(const u of Q){L[i]=u.label;const S=R.map(({j,l,Q},idx)=>{const jj=j??R[idx].i;return {i:jj,Q:Q.filter(v=>compatible(i,u,jj,v))};});if(S.every(x=>x.Q.length))csp(S,L);if(seen>15000)break;}
}
csp(D.map((Q,i)=>({i,Q})),[]);

if(seen>15000)return {verdict:'cap'};
const nz=[...classes.keys()].filter(k=>k.includes('1'));
return {verdict:!contained?'no-path':rank===0?'rank-zero':nz.length!==3?'class-obstruction':'survivor',rank,classes:[...classes],contained,arc};
}
const calibration=solve(props(T));
assert.equal(calibration.rank,1);assert.equal(calibration.contained,1);assert.equal(calibration.classes.length,1);
console.log('non-symmetric 40-tet calibration',calibration);
const base=Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7]);
const positive=solve(props(base));assert.equal(positive.rank,1);assert.equal(positive.classes.length,1);
console.log('seven-tet positive calibration',positive);
const S=moves(init,1).flatMap(s=>moves(s,2)).flatMap(s=>moves(s,2))[0], W=synth(S), stats={};
for(const [i,G]of W.entries()){const R=solve(pgraph(G.Y,S.T.length));const id=R.verdict+(R.verdict==='survivor'?'/'+R.rank:'');stats[id]=(stats[id]||0)+1;if(!['no-path','rank-zero'].includes(R.verdict)){assert.equal(R.classes.length,0);console.log(i,R);}}
assert.equal(W.length,628); assert.deepEqual(stats,{'no-path':455,'rank-zero':166,'class-obstruction':7});
console.log(W.length,stats);
