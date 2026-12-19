import { pathToFileURL } from 'node:url';
import assert from 'node:assert/strict';
import { graph,moves,init,synth } from './verify-relative-cone-sat.mjs';
import {T,props} from './verify-solid-torus-rotation-calibration.mjs';
function pgraph(F,n){const L=Array.from({length:n},()=>[]),B=Array.from({length:n},()=>[]);for(const [key,Q]of F){if(Q.length===2){const [a,b]=Q.map(x=>x[0]);L[a].push(b);L[b].push(a);}else{B[Q[0][0]].push(key);}}return {L,B};}
function solve(P,{starDegree=true,fast=false,pathCap=4000,cspCap=15000,onRoutes=null}={}) {
  let truncated=false;
  const n=P.L.length,E=new Map();
  const reachable=new Set([0]); for(const u of reachable)for(const v of P.L[u])reachable.add(v);
  if(reachable.size!==n)return {verdict:'disconnected'};
  const k=x=>[...x].sort((a,b)=>a-b).join(',');
for(let u=0;u<n;u++)for(const v of P.L[u])if(u<v)E.set(k([u,v]),E.size);
const bit=(u,v)=>1n<<BigInt(E.get(k([u,v]))), basis=[];
function red(x,ins=false){let free=0n;while(x){const j=x.toString(2).length-1;if(!basis[j]){if(ins){basis[j]=x;return x;}const b=1n<<BigInt(j);free^=b;x^=b;}else x^=basis[j];}return free;}
const cnt=Array(8).fill(0);
for(let s=0;s<n;s++)(function run(path,mask){const u=path.at(-1);if(path.length>=3&&P.L[u].includes(s)){if(path[1]<u){cnt[path.length]++;if(path.length<=6||P.L.some((qq,x)=>!path.includes(x)&&qq.filter(v=>path.includes(v)).length>=2))red(mask^bit(u,s),true);}return;}if(path.length===7)return;for(const v of P.L[u])if(v>s&&!path.includes(v)&&!path.slice(1,-1).some(w=>P.L[w].includes(v)))run([...path,v],mask^bit(u,v));})([s],0n);
const rank=E.size-n+1-basis.filter(Boolean).length;
if(fast&&rank===0)return {verdict:'rank-zero',rank};
const ports=P.B.flatMap((xs,i)=>xs.map(x=>[x,i])).sort(([a],[b])=>a.localeCompare(b));
function geod(a,b){let q=[a],prev=new Map([[a,null]]);for(let i=0;i<q.length;i++)for(const v of P.L[q[i]])if(!prev.has(v)){q.push(v);prev.set(v,q[i]);}let mask=0n,d=0;for(let v=b;prev.get(v)!==null;v=prev.get(v)){d++;mask^=bit(v,prev.get(v));}return {mask,d};}
const comparisons=[];
function label(x,s,t){return red(x^geod(0,s).mask^geod(0,t).mask);}
function forced(e,s,t){const ok=i=>!P.B[i].length||e.every(x=>P.B[i].some(f=>f.split(',').includes(x)));let v=0,found=0,terms=0,amb=null, paths=[];function dfs(a,mask,path){if(terms>pathCap){truncated=true;return};terms++;if(a===t){found++;const r=red(mask^geod(s,t).mask);if(r){v++;amb??=path;}paths.push({path, label:label(mask,s,t)});return;}for(const z of P.L[a])if(ok(z)&&!path.includes(z)&&!path.slice(0,-1).some(w=>P.L[w].includes(z)))dfs(z,mask^bit(a,z),[...path,z]);}dfs(s,0n,[s]);return {found,v,terms,amb,paths};}
for(let i=0;i<ports.length;i++)for(let j=0;j<i;j++){const [a,s]=ports[i],[b,t]=ports[j];const e=a.split(',').filter(x=>b.split(',').includes(x));if(e.length!==2)continue;
 comparisons.push({edge:e.join(','),forced:forced(e,s,t)});
}
if(truncated)return {verdict:'cap'};
//console.log(JSON.stringify({n, edges:E.size, cycleRank:E.size-n+1,shortCycles:cnt,shortRank:basis.filter(Boolean).length,comparisons}));
const tris=ports.map(([f])=>f.split(','));
const ev=comparisons.map(x=>x.edge.split(','));
const A=tris.map(()=>[]);ev.forEach((e,j)=>{let [s,t]=tris.map((x,i)=>e.every(a=>x.includes(a))?i:-1).filter(i=>i>=0);A[s].push([t,j]);A[t].push([s,j]);});

const D=comparisons.map(x=>x.forced.paths);
const fset=new Set(tris.map(k));
function compatible(i,u,j,v){const a=ev[i],b=ev[j],common=[...new Set([...a,...b])],O=u.path.filter(x=>v.path.includes(x));
 if(common.length===4)return O.every(t=>P.B[t].length===2&&common.every(x=>P.B[t].some(f=>f.split(',').includes(x))));
 if(fset.has(k(common)))return O.length===1 && P.B[O[0]].includes(k(common));
 return O.length<=1 || O.length===2&&P.L[O[0]].includes(O[1]);}
let arc=0;
for(let changed=true;changed;){changed=false;for(let i=0;i<D.length;i++){const d=D[i].filter(u=>D.every((Q,j)=>j===i||Q.some(v=>compatible(i,u,j,v))));if(d.length<D[i].length){arc+=D[i].length-d.length;changed=true;D[i]=d;}}}
let seen=0,contained=0,classes=new Map();
function recover(root, ins, x){
 let rem=0n;
 while(x){
  const j=x.toString(2).length-1, b=1n<<BigInt(j);
  if(root[j])x^=root[j];
  else if(ins){root[j]=x;return x;}
  else{rem^=b;x^=b;}
 }
 return rem;
}
const parity2=x=>x.toString(2).split('1').length-1&1;
function routeClasses(Q){
 const L=Q.map(q=>q.label), C=P.B.map(ports=>ports.flatMap(s=>s.split(',')).reduce((m,a)=>m|1<<Number(a),0));
 for(let i=0;i<Q.length;i++){
  const mask=ev[i].reduce((m,x)=>m|1<<Number(x),0);
  for(const t of Q[i].path) C[t]|=mask;
 }
 for(let t=0;t<n;t++){
  const outside=C[t].toString(2).split('1').length-1;
  if((!P.B[t].length && outside>3) || (P.B[t].length===1 && outside!==3) || outside>4) return [];
 }
 for(let i=0;i<Q.length;i++){
  const mask=ev[i].reduce((m,x)=>m|1<<Number(x),0), path=new Set(Q[i].path);
  for(let t=0;t<n;t++)if((C[t]&mask)===mask&&!path.has(t))return [];
 }
 if(starDegree)for(let v=0;v<7;v++){
  const Y=C.map((m,t)=>(m>>v&1)?1:P.B[t].length||m.toString(2).split('1').length-1===3?0:-1);
  const D=P.B.map(L=>3-L.filter(f=>f.split(',').includes(String(v))).length);
  const root=Y.findIndex((a,t)=>a===1&&P.B[t].length);
  if(root<0)throw Error('missing marked star');
  for(let changed=true;changed;){
   changed=false;
   for(let t=0;t<n;t++)if(Y[t]!==0){
    const a=P.L[t].filter(u=>Y[u]===1).length,U=P.L[t].filter(u=>Y[u]===-1);
    if(a>D[t]||a+U.length<D[t]){
     if(Y[t]===1)return [];
     Y[t]=0;changed=true;
    }else if(Y[t]===1&&U.length&&(a===D[t]||a+U.length===D[t])){
     U.forEach(u=>Y[u]=a===D[t]?0:1);changed=true;
    }
   }
   const reached=new Set([root]);
   for(const u of reached)for(const w of P.L[u])if(Y[w]!==0)reached.add(w);
   for(let t=0;t<n;t++)if(!reached.has(t)){
    if(Y[t]===1)return [];
    if(Y[t]===-1){Y[t]=0;changed=true;}
   }
  }
 }
 const rel=[];
 for(let i=0;i<7;i++){
  recover(rel,true,ev.reduce((s,e,j)=>s^(e.includes(String(i))?L[j]:0n),0n));
  // Any cycle in the induced graph of known incident tets stays in the star.
  const R=new Map();
  for(let a=0;a<n;a++)if((C[a]>>i&1)&&!R.has(a)){
   const Q=[a];R.set(a,0n);
   for(let b=0;b<Q.length;b++)for(const v of P.L[Q[b]])if((C[v]>>i&1)&&!R.has(v)){Q.push(v);R.set(v,R.get(Q[b])^bit(Q[b],v));}
  }
  for(const [u,a]of R)for(const v of P.L[u])if(v>u&&R.has(v))recover(rel,true,red(a^R.get(v)^bit(u,v)));
 }
 const root=Array(14).fill(null),p=[0];root[0]=0n;
 for(const t of p)for(const [j,e]of A[t])if(root[j]===null){p.push(j);root[j]=root[t]^L[e];}
 const rows=ev.map((vs,e)=>{
  const [s,t]=tris.map((x,i)=>vs.every(a=>x.includes(a))?i:-1).filter(i=>i>=0);
  return recover(rel,false,L[e]^root[s]^root[t]);
 });
 const selected=[];for(const row of rows)recover(selected,true,row);
 const pivot=selected.flatMap((_,i)=>[1n<<BigInt(i)]);
 assert(pivot.length<=2);
 const got=[];
 for(let z=0;z<(1<<pivot.length);z++){
  const test=pivot.reduce((m,b,i)=>m^((z>>i&1)?b:0n),0n);
  got.push(rows.map(r=>parity2(r&test)).join(''));
 }
 return got;
}
// Propagate two necessary consequences of a partial route assignment.
const masks=ev.map(E=>E.reduce((m,x)=>m|1<<Number(x),0));
const initial=P.B.map(B=>B.flatMap(f=>f.split(',')).reduce((m,x)=>m|1<<Number(x),0));
const capacity=P.B.map(B=>B.length<=1?3:4);
function select(known,done,L,i,route){
 const Y=known.slice(), updated=route.path.filter(t=>(Y[t]|masks[i])!==Y[t]);
 for(const t of updated){
  Y[t]|=masks[i];
  if(Y[t].toString(2).split('1').length-1>capacity[t])return null;
 }
 // A tetrahedron with both boundary labels must lie on their full edge link.
 for(const j of done)if(updated.some(t=>(Y[t]&masks[j])===masks[j]&&!L[j].path.includes(t)))return null;
 for(let t=0;t<n;t++)if((Y[t]&masks[i])===masks[i]&&!route.path.includes(t))return null;
 return Y;
}
function csp(dom,L,known=initial,done=[]){if(++seen>cspCap)return;
 if(!dom.length){
  const result=routeClasses(L);if(result.length){contained++;if(onRoutes)onRoutes(L.map((q,i)=>[ev[i],q.path]));}
  for(const c of result)if(c.includes('1'))classes.set(c,(classes.get(c)||0)+1);
  return;
 }
 dom.sort((x,y)=>x.Q.length-y.Q.length);
 const {i,Q}=dom[0],R=dom.slice(1);
 for(const u of Q){const Y=select(known,done,L,i,u);if(!Y)continue;L[i]=u;const S=R.map(({j,l,Q},idx)=>{const jj=j??R[idx].i;return {i:jj,Q:Q.filter(v=>compatible(i,u,jj,v))};});if(S.every(x=>x.Q.length))csp(S,L,Y,[...done,i]);if(seen>cspCap)break;}
}
csp(D.map((Q,i)=>({i,Q})),[]);

if(seen>cspCap)return {verdict:'cap'};
const nz=[...classes.keys()].filter(k=>k.includes('1'));
return {verdict:!contained?'no-path':rank===0?'rank-zero':nz.length!==3?'class-obstruction':'survivor',rank,classes:[...classes],contained,arc};
}
if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
const calibration=solve(props(T));
assert.equal(calibration.rank,1);assert.equal(calibration.contained,1);assert.equal(calibration.classes.length,1);
console.log('non-symmetric 40-tet calibration',calibration);
const base=Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7]);
const positive=solve(props(base));assert.equal(positive.rank,1);assert.equal(positive.classes.length,1);
console.log('seven-tet positive calibration',positive);
const S=moves(init,1).flatMap(s=>moves(s,2)).flatMap(s=>moves(s,2))[0], W=synth(S), stats={};
for(const [i,G]of W.entries()){const R=solve(pgraph(G.Y,S.T.length));const id=R.verdict+(R.verdict==='survivor'?'/'+R.rank:'');stats[id]=(stats[id]||0)+1;if(!['no-path','rank-zero'].includes(R.verdict)){assert.equal(R.classes.length,0);assert.equal(R.classes.length,0);console.log(i,R);}}
assert.equal(W.length,628); assert.deepEqual(stats,{'no-path':620,'rank-zero':8});
console.log(W.length,stats);
}
export {solve};
