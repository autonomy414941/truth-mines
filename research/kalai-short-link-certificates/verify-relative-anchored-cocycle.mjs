import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {K,del,graph} from './verify-relative-cone-sat.mjs';
import { T as calibrated } from './verify-solid-torus-rotation-calibration.mjs';
function testedScaffold(seed,rad=2){
 let T=calibrated.map(q=>[...q]),B=graph(T).F,counts=T.map(()=>0);
 for(const [,q]of B)if(q.length===1)counts[q[0][0]]++;
 if(counts.some(c=>c>1)){
  let k=1+Math.max(...T.flat());T=T.flatMap((t,i)=>{if(counts[i]<2)return [t];const c=k++;return t.map((_,j)=>[...del(t,j),c]);});
  B=graph(T).F;counts=T.map(()=>0);for(const q of B.values())if(q.length===1)counts[q[0][0]]++;
 }
 const N=T.length,ports=new Map([...B].filter(([,q])=>q.length===1)),g=T.map(()=>[]),pairs=[];
 for(const q of B.values())if(q.length===2){const [[a],[b]]=q;g[a].push(b);g[b].push(a);pairs.push([a,b]);}
 const L=[...ports].map(([k,[[a]]])=>[a,ports.get(K(k.split(',').map(x=>2*Number(x)%7)))[0][0]]);
 if(new Set(L.map(([a])=>a)).size!==14)throw Error("multiple ports per facet");
 const base=T.map(()=>-1);for(const [a,b]of L)base[a]=b;
 const inner=base.flatMap((x,i)=>x<0?[i]:[]);
 const D=g.map((_,i)=>{let d=g.map(()=>-1),Q=[i];d[i]=0;for(let k=0;k<Q.length;k++)for(const j of g[Q[k]])if(d[j]<0){d[j]=d[Q[k]]+1;Q.push(j);}return d;});
 const rand=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296);
 function perm(x){const A=base.slice();for(let i=0;i<x.length;i++)A[x[i]]=i>=x.length-x.length%3?x[i]:x[3*Math.floor(i/3)+(i+1)%3];return A;}
 function score(x){const A=perm(x);let s=0;
  let core=[12,22,17,29,30,20,28,26];
  const used=T.map(()=>new Set());
  for(let k=0;k<3;k++){for(let i=0;i<core.length;i++){const a=core[i],b=core[(i+1)%core.length];used[a].add(b);used[b].add(a);}core=core.map(a=>A[a]);}
  for(let a=0;a<T.length;a++)s+=100*Math.max(0,used[a].size+counts[a]-4);for(const [a,b]of pairs)if(D[A[a]][A[b]]!==1)s+=8;for(const i of inner)for(const [a,b]of L)s+=0.12*Math.abs(D[i][a]-D[A[i]][b]);return s;}
 let best=inner,bs=score(best);
 for(let r=0;r<6;r++){
  let l=inner.slice();for(let i=l.length-1;i>0;i--){const j=Math.floor(rand()*(i+1));[l[i],l[j]]=[l[j],l[i]];}let ls=score(l);
  for(let i=0;i<2500;i++){
   const a=Math.floor(rand()*l.length),b=Math.floor(rand()*l.length);[l[a],l[b]]=[l[b],l[a]];const s=score(l),temp=1.2+10*(2500-i)/2500;
   if(s<ls||rand()<Math.exp((ls-s)/temp)){ls=s;if(ls<bs){best=l.slice();bs=ls;}}else [l[a],l[b]]=[l[b],l[a]];
  }
 }
 const A=perm(best);if(A.some((a,i)=>A[A[a]]!==i))throw Error("incomplete action");
 return {T,F:B,A:A.flatMap(a=>[4*a,4*a+1,4*a+2,4*a+3]),fit:bs,kept:pairs.filter(([a,b])=>D[A[a]][A[b]]===1).length};
}
function nodeCollective(S,{limit=0,rad=2,match=false}={}){
 const T=S.T,N=T.length,B=S.F,cs=[],A=S.A.filter((_,i)=>i%4===0).map(x=>Math.floor(x/4)),A0=T.map(()=>[]),ports=T.map(()=>0);
 let vars=0;const fresh=()=>++vars;
 const ub=(W,cap,gate=[])=>{
  if(cap<0){cs.push(gate);return;}if(cap>=W.length)return;if(cap===0){for(const w of W)cs.push([...gate,-w]);return;}
  let R=[];for(const w of W){const Q=Array.from({length:cap},fresh);cs.push([...gate,-w,Q[0]]);
   R.forEach((r,i)=>{cs.push([...gate,-r,Q[i]]);cs.push(i===cap-1?[...gate,-w,-r]:[...gate,-w,-r,Q[i+1]]);});R=Q;
  }
 };
 const E0=new Set(),byPair=new Map();
 for(const q of B.values())if(q.length===2){const [[a],[b]]=q;A0[a].push(b);A0[b].push(a);E0.add(K([a,b]));}else ports[q[0][0]]++;
 const D=A0.map((_,i)=>{const q=[i],d=A0.map(()=>-1);d[i]=0;for(let k=0;k<q.length;k++)for(const j of A0[q[k]])if(d[j]<0){d[j]=d[q[k]]+1;q.push(j);}return d;});

 const pp=Array.from({length:N},()=>[]);
 for(const [k,q]of B)if(q.length===1)pp[q[0][0]].push(k.split(',').map(Number));
 const allowed=(i,j)=>{
  if(pp[i].length&&pp[j].length&&pp[i].length!==pp[j].length)return false;
  if(pp[i].length===1&&pp[j].length===1)return pp[i][0].filter(v=>pp[j][0].includes(v)).length===2;
  return true;
 };
 for(let i=0;i<N;i++)for(let j=0;j<i;j++)if(allowed(i,j)&&allowed(A[i],A[j])&&allowed(A[A[i]],A[A[j]])&&Math.min(D[i][j],D[A[i]][A[j]],D[A[A[i]]][A[A[j]]])<=rad){
   const k=K([i,j]);byPair.set(k,[fresh()]);
 }
 const pool=T.map(()=>[]);
 for(const [k,[w]]of byPair){const [a,b]=k.split(',').map(Number),u=byPair.get(K([A[a],A[b]]))[0];
  if(u!==w)cs.push([-u,w],[-w,u]);pool[a].push(w);pool[b].push(w);
 }
 for(const [i,Q]of pool.entries()){const d=4-ports[i];ub(Q,d);ub(Q.map(w=>-w),Q.length-d);}

 const remove=[...E0].filter(k=>byPair.has(k)).map(k=>-byPair.get(k)[0]),missing=E0.size-remove.length;if(limit>0)ub(remove,limit-missing);
 return {vars,cs,edgeMap:[...byPair].map(([k,v])=>[k,v[0]]),ports:[...B].filter(([,q])=>q.length===1)};
}
function pgraph(F,n){const L=Array.from({length:n},()=>[]),B=Array.from({length:n},()=>[]);for(const [key,Q]of F){if(Q.length===2){const [a,b]=Q.map(x=>x[0]);L[a].push(b);L[b].push(a);}else{B[Q[0][0]].push(key);}}return {L,B};}
import {solve} from './verify-relative-short-homology.mjs';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
const S=testedScaffold(4,2), R=nodeCollective(S,{limit:32,rad:2,match:true}), n=S.T.length;
const F=R.ports, Port=pgraph(new Map(F),n), C=R.cs;
const fresh=()=>++R.vars;
const y=Array.from({length:n},()=>Array.from({length:7},fresh));
const p=Array.from({length:n},()=>Array.from({length:7},fresh));
const pair=Array.from({length:7},(_,a)=>Array.from({length:7-a-1},(_,i)=>[a,a+1+i])).flat();
const z=Array.from({length:n},()=>pair.map(fresh)), star=Array.from({length:n},()=>pair.map(()=>[]));
const lambda=new Map();
const cbit=(a,b)=>((((b-a+10)%7)-3-(b-a))/7)&1;
function ub(A,k,gate){
 if(k<0){C.push(gate);return;}if(k===0){for(const v of A)C.push([...gate,-v]);return;}
 let prev=[];for(const v of A){const W=Array.from({length:k},fresh);C.push([...gate,-v,W[0]]);
  prev.forEach((a,i)=>{C.push([...gate,-a,W[i]]);C.push(i===k-1?[...gate,-a,-v]:[...gate,-a,-v,W[i+1]]);});
  prev=W;
 }
}
for(let t=0;t<n;t++){
 const M=new Set(Port.B[t].flatMap(f=>f.split(',').map(Number)));
 if(M.size)for(let a=0;a<7;a++)C.push([M.has(a)?y[t][a]:-y[t][a]]);else ub(y[t],3,[]);
 for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)for(let c=b+1;c<7;c++)if(cbit(a,b)^cbit(b,c)^cbit(a,c))C.push([-y[t][a],-y[t][b],-y[t][c]]);
 for(const [j,[a,b]]of pair.entries()){
  const q=z[t][j],u=y[t][a],v=y[t][b];
  C.push([-q,u],[-q,v],[-u,-v,q]);
  const i=p[t][a],k=p[t][b],g=[-u,-v];
  if(cbit(a,b))C.push([...g,i,k],[...g,-i,-k]);else C.push([...g,-i,k],[...g,i,-k]);
 }
}
for(const [key,b]of R.edgeMap){
 const [u,v]=key.split(',').map(Number), l=fresh();lambda.set(key,l);
 for(let a=0;a<7;a++){
  const g=[-b,-y[u][a],-y[v][a]],i=p[u][a],j=p[v][a];
  C.push([...g,-i,-j,-l],[...g,-i,j,l],[...g,i,-j,l],[...g,i,j,-l]);
 }
 for(let k=0;k<21;k++){
  const w=fresh(),a=z[u][k],c=z[v][k];
  C.push([-w,b],[-w,a],[-w,c],[w,-b,-a,-c]);star[u][k].push(w);star[v][k].push(w);
 }
}
for(let u=0;u<n;u++)for(let k=0;k<21;k++){
 const [a,b]=pair[k],h=2-Port.B[u].filter(f=>{const T=f.split(',').map(Number);return T.includes(a)&&T.includes(b);}).length;
 const Z=star[u][k],g=[-z[u][k]];
 ub(Z,h,g);
 if(h===1)C.push([...g,...Z]);if(h===2)for(const x of Z)C.push([...g,...Z.filter(v=>v!==x)]);
}
const core=[12,22,17,29,30,20,28,26];
const keys=core.map((a,i)=>K([a,core[(i+1)%core.length]]));
const by=new Map(R.edgeMap);
console.log('essential 8-cycle anchors',keys.map(k=>[k,by.get(k)??null]));
assert(keys.every(k=>by.has(k)));
for(const k of keys)C.push([by.get(k)]);
let anchors=core,parities=[];
const act=S.A.filter((_,i)=>i%4===0).map(x=>x/4);
for(let k=0;k<3;k++){
 const E=anchors.map((a,i)=>K([a,anchors[(i+1)%anchors.length]]));
 let b=lambda.get(E[0]);
 for(const e of E.slice(1)){
  const a=b,c=lambda.get(e),t=fresh();
  C.push([-a,-c,-t],[-a,c,t],[a,-c,t],[a,c,-t]);b=t;
 }
 parities.push(b);anchors=anchors.map(a=>act[a]);
}
C.push(parities);
const root=fs.mkdtempSync(path.join(os.tmpdir(),'port-mini-')), file=path.join(root,'run.cnf'),proof=path.join(root,'proof.drat');
const active=new Map(R.edgeMap), learned=new Set();
function learnCycles(P){
 let k=0;
 function add(E){
  const sig=E.slice().sort().join(';');if(learned.has(sig))return;
  learned.add(sig);k++;
  const gate=E.map(e=>-active.get(e)), Z=E.map(e=>lambda.get(e));let a=Z[0];
  for(const b of Z.slice(1)){const t=fresh();C.push([...gate,-a,-b,-t],[...gate,-a,b,t],[...gate,a,-b,t],[...gate,a,b,-t]);a=t;}
  C.push([...gate,-a]);
 }
 for(let r=0;r<n;r++)(function go(D,E){
  const a=D.at(-1);
  if(D.length>=3&&P.L[a].includes(r)){if(D[1]<a)add([...E,K([a,r])]);return;}
  if(D.length===6)return;
  for(const b of P.L[a])if(b>r&&!D.includes(b)&&!D.slice(1,-1).some(c=>P.L[c].includes(b)))go([...D,b],[...E,K([a,b])]);
 })([r],[]);
 return k;
}
function sat(){
 fs.writeFileSync(file,"p cnf "+R.vars+" "+C.length+"\n"+C.map(q=>q.join(" ")+" 0").join("\n")+"\n");
 const z=spawnSync('cadical',['-q',file,proof],{encoding:'utf8',timeout:15000,maxBuffer:10_000_000});
 if(z.status===20){
  const t=spawnSync('drat-trim',[file,proof,'-q'],{encoding:'utf8',timeout:8000});
  console.log('unsat proof checker',t.status,(t.stdout??'').split('\n').filter(s=>/VERIFIED|FAILED/.test(s)).join(' '),t.error?.message??'');
  return {status:z.status,verified:t.status===0&&/VERIFIED/.test(t.stdout??'')};
 }
 if(z.status!==10)return {status:z.status};
 const M=z.stdout.split('\n').filter(s=>s.startsWith('v ')).flatMap(s=>s.split(' ').slice(1).map(Number)).filter(i=>i!==0);
 const literals=new Int8Array(R.vars+1), L=Array.from({length:R.vars*2+2},()=>[]),sat=new Uint8Array(C.length), rem=new Int32Array(C.length);
 const id=x=>x>0?2*x:2*(-x)+1;
 for(const [i,cl]of C.entries()){rem[i]=cl.length;if(cl.length===1)M.push(cl[0]);cl.forEach(x=>L[id(x)].push(i));}
 for(let i=0;i<M.length;i++){
  const x=M[i],u=Math.abs(x),v=Math.sign(x);if(literals[u]){if(literals[u]!==v)throw Error('partial contradiction');continue;}literals[u]=v;
  for(const j of L[id(x)])sat[j]=1;
  for(const j of L[id(-x)])if(!sat[j]){if(!--rem[j])throw Error('unit contradiction');if(rem[j]===1)M.push(C[j].find(w=>!literals[Math.abs(w)]));}
 }
 return {status:z.status,literals};
}
console.log('mini CNF',R.vars,C.length);
const begin=Date.now(),counts={};let checked=0, verified=false;
while(Date.now()-begin<42000&&checked<15){
 const r=sat();if(r.status!==10){console.log('solver',r.status,r.verified??null);verified=r.status===20&&r.verified;break;}
 const F0=new Map(F), A=R.edgeMap.filter(([,x])=>r.literals[x]>0);
 for(const [k]of A)F0.set('new '+k,k.split(',').map(x=>[Number(x)]));
 const P0=pgraph(F0,n);
 if(P0.L.some((row,i)=>row.length+P0.B[i].length!==4))throw Error('incomplete graph');
 const connected=new Set([0]);for(const v of connected)for(const u of P0.L[v])connected.add(u);
 const added=learnCycles(P0), out=connected.size===n?solve(P0):{verdict:'disconnected'};
 console.log('graph',++checked,'learned',added,out.verdict,out.rank??null);
 counts[out.verdict]=(counts[out.verdict]||0)+1;
 if(!added)break; // Never add a graph-model blocking clause.
}
console.log('sample',checked,counts);
// The proof and input remain in the dedicated scratch directory.
assert(verified,'the finite anchored obstruction was not independently certified');
}
export {testedScaffold,nodeCollective,pgraph};
