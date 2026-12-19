import assert from 'node:assert/strict';
import {T,props} from './verify-solid-torus-rotation-calibration.mjs';
import { pathToFileURL } from 'node:url';
function cutReduce(P){
const steps=[];
while(true){
 const n=P.L.length, E=[];
 for(let u=0;u<n;u++){for(const v of P.L[u])if(u<v)E.push([u,v]);for(const p of P.B[u])E.push([u,n,p]);}
 const A=Array.from({length:n+1},()=>[]);
 E.forEach(([u,v],i)=>{A[u].push([v,i]);A[v].push([u,i]);});
 const roots=Array(n+1).fill(null),prev=Array(n+1).fill(-1), tree=new Set(),q=[n];roots[n]=0n;
 for(let i=0;i<q.length;i++)for(const [v,j]of A[q[i]])if(roots[v]===null){q.push(v);tree.add(j);prev[v]=j;roots[v]=roots[q[i]]^1n<<BigInt(j);}
 if(q.length!==n+1)return {error:'disconnected',steps};
 const sig=E.map(()=>0n);
 for(let i=0;i<E.length;i++)if(!tree.has(i)){const [u,v]=E[i];const c=roots[u]^roots[v]^1n<<BigInt(i);for(let j=0;j<E.length;j++)if(c>>BigInt(j)&1n)sig[j]^=1n<<BigInt(i);}
 if(sig.some(x=>!x)||new Set(sig).size<sig.length)return {error:'cut-less-four',steps};
 const singles=new Set(sig),pairs=new Map(), seen=new Set();
 for(let i=0;i<sig.length;i++)for(let j=0;j<i;j++){
  const z=sig[i]^sig[j];if(singles.has(z))return {error:'cut-less-four',steps};
  const Q=pairs.get(z)??[];
  for(const [a,b]of Q)if(![a,b].includes(i)&&![a,b].includes(j)){
   const cut=[i,j,a,b].reduce((s,x)=>s|1n<<BigInt(x),0n);
   let D=0n;for(let u=0;u<n;u++)if(parity(roots[u]&cut))D|=1n<<BigInt(u);
   if(D&(D-1n))seen.add(D);
  }
  Q.push([i,j]);pairs.set(z,Q);
 }
 const all=[...seen];
 for(const b of all)for(const c of all)if((b&c)&&(b&~c)&&(c&~b))return {error:'crossing-four-cuts',steps};
 const M=all.filter(b=>!all.some(c=>b!==c&&!(b&~c)));
 if(!M.length)return {P,steps};
 const idx=Array(n).fill(-1), id=[];
 for(const B of M){const J=idx.flatMap((_,u)=>(B>>BigInt(u)&1n)?[u]:[]);J.forEach(u=>idx[u]=id.length);id.push(J);}
 for(let i=0;i<n;i++)if(idx[i]<0){idx[i]=id.length;id.push([i]);}
 const L=id.map(()=>[]), B=id.map(()=>[]);
 for(const [u,v,p] of E)if(v===n){B[idx[u]].push(p);}else if(idx[u]!==idx[v]){L[idx[u]].push(idx[v]);L[idx[v]].push(idx[u]);}
 if(L.some((row,i)=>new Set(row).size!==row.length||row.length+B[i].length!==4))return {error:'bad-collapse',steps};
 steps.push([n,L.length]);P={L,B};
}
function parity(x){let p=0;while(x){p^=1;x&=x-1n;}return p;}
}
function surgery(m,n) {
  assert(m>=5&&n>=5);
  const base=Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7]);
  const P=props(base), x=(i,j)=>7+(i+m)%m*n+(j+n)%n;
  const L=P.L.map(r=>[...r]), B=P.B.map(r=>[...r]), near=[x(1,0),x(0,1),x(-1,0),x(0,-1)];
  for(let i=0;i<m;i++)for(let j=0;j<n;j++){L[x(i,j)]=[x(i+1,j),x(i-1,j),x(i,j+1),x(i,j-1)].filter(u=>u!==7);B[x(i,j)]=[];}
  const v=L[0].slice();v.forEach((u,i)=>{L[u]=L[u].map(w=>w===0?near[i]:w);L[near[i]].push(u);});
  for(const [i,p]of B[0].entries())B[near[i+2]].push(p);
  const retained=L.map((_,i)=>i).filter(i=>i!==0&&i!==7);
  return {L:retained.map(i=>L[i].map(u=>retained.indexOf(u))),B:retained.map(i=>B[i])};
}
function doubleSurgery(m,n) {
 const bottom=Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7]);
 const ren=new Map([[7,0],[8,1],[9,4],[7+m,2],[8+m,3]]);
 const tets=bottom.slice(2);
 for(let i=0;i<m;i++)for(let j=0;j<n;j++)if(j!==0||i>1){
  const t=[7+i,7+(i+1)%m,7+m+j,7+m+(j+1)%n];
  tets.push(t.map(v=>ren.get(v)??v));
 }
 return props(tets);
}
function sixBallSides(P, edgeCap=130) {
 const n=P.L.length,E=[];
 for(let u=0;u<n;u++){
  for(const v of P.L[u])if(u<v)E.push([u,v]);
  for(const p of P.B[u])E.push([u,n]);
 }
 if(E.length>edgeCap)return [];
 const A=Array.from({length:n+1},()=>[]);
 E.forEach(([u,v],i)=>{A[u].push([v,i]);A[v].push([u,i]);});
 const roots=Array(n+1).fill(null),tree=new Set(),q=[n];roots[n]=0n;
 for(let i=0;i<q.length;i++)for(const [v,j]of A[q[i]])if(roots[v]===null){
  q.push(v);tree.add(j);roots[v]=roots[q[i]]^1n<<BigInt(j);
 }
 if(q.length!==n+1)return [];
 const sig=E.map(()=>0n), bits=E.map((_,i)=>1n<<BigInt(i));
 for(let i=0;i<E.length;i++)if(!tree.has(i)){
  const [u,v]=E[i],c=roots[u]^roots[v]^bits[i];
  for(let j=0;j<E.length;j++)if(c&bits[j])sig[j]^=bits[i];
 }
 const triples=new Map(),cuts=new Set();
 for(let i=0;i<E.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const z=sig[i]^sig[j]^sig[k], D=bits[i]|bits[j]|bits[k], old=triples.get(z)??[];
  for(const C of old)if(!(C&D))cuts.add(C|D);
  old.push(D);triples.set(z,old);
 }
 const sides=[];
 for(const c of cuts){
  const I=roots.slice(0,-1).flatMap((r,u)=>parityBig(r&c)?[u]:[]);
  if(I.length<4)continue;
  const Q=new Set(I),edges=I.reduce((sum,u)=>sum+P.L[u].filter(v=>Q.has(v)).length,0)/2;
  if(edges>=I.length) sides.push(I);
 }
 return sides;
}
function addBallCycles(P,sides,bit,add) {
 for(const I of sides){
  const vertices=new Set(I),R=new Map();
  for(const s of I)if(!R.has(s)){
   const Q=[s];R.set(s,0n);
   for(let i=0;i<Q.length;i++)for(const v of P.L[Q[i]])if(vertices.has(v)&&!R.has(v)){
    Q.push(v);R.set(v,R.get(Q[i])^bit(Q[i],v));
   }
  }
  for(const u of I)for(const v of P.L[u])if(v>u&&vertices.has(v))add(R.get(u)^R.get(v)^bit(u,v));
 }
}
function parityBig(x){let p=0;while(x){p^=1;x&=x-1n;}return p;}

function rank7(P,sides=[]) {
 const n=P.L.length,E=new Map(), k=(u,v)=>u>v?u*n+v:v*n+u;
 for(let u=0;u<n;u++)for(const v of P.L[u])if(u<v)E.set(k(u,v),E.size);
 const bit=(u,v)=>1n<<BigInt(E.get(k(u,v))), basis=[];
 function add(x){while(x){const j=x.toString(2).length-1;if(!basis[j]){basis[j]=x;return;}x^=basis[j];}}
 for(let s=0;s<n;s++)(function run(path,mask){
  const u=path.at(-1);
  if(path.length>=3&&P.L[u].includes(s)){
   if(path[1]<u && (path.length<=6||P.L.some((row,x)=>!path.includes(x)&&row.filter(v=>path.includes(v)).length>=2)))add(mask^bit(u,s));
   return;
  }
  if(path.length===7)return;
  for(const v of P.L[u])if(v>s&&!path.includes(v)&&!path.slice(1,-1).some(w=>P.L[w].includes(v)))run([...path,v],mask^bit(u,v));
 })([s],0n);
 addBallCycles(P,sides,bit,add);
 return E.size-n+1-basis.filter(Boolean).length;
}
if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const {steps,error}=cutReduce(props(T));
  assert.deepEqual(steps,[]);assert.equal(error,undefined);
  const Q0=doubleSurgery(7,7),I0=sixBallSides(Q0);
  assert(I0.some(I=>I.length===47&&I.every(u=>u>=5)));
  assert.equal(rank7(Q0,I0),1);
  for(const [m,n]of [[8,8],[9,11],[13,13]]){
   const P=surgery(m,n), R=cutReduce(P);
   assert.deepEqual(R.steps,[[m*n+5,7]]);
   const before=rank7(P),after=rank7(R.P);
   assert.equal(before,3);assert.equal(after,1);
   console.log({m,n,tetrahedra:P.L.length,before,after});
   const Q=doubleSurgery(m,n),z=cutReduce(Q);
   assert.equal(rank7(Q),3);assert.deepEqual(z.steps,[]);assert.equal(z.error,undefined);
   const I=Array.from({length:m*n-2},(_,i)=>i+5);
   assert.equal(I.reduce((s,u)=>s+Q.L[u].filter(v=>v<5).length+Q.B[u].length,0),6);
   assert.equal(rank7(Q,[I]),1);
   console.log({bipyramid:m+'x'+n,rank:rank7(Q),afterSixBallRelations:rank7(Q,[I]),fourCutSteps:z.steps});
  }
}
export {cutReduce,sixBallSides,addBallCycles,doubleSurgery};
