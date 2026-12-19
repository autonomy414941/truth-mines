import {addBoundaryGeometry} from './verify-relative-orbit-guard.mjs';
import {testedScaffold,nodeCollective,pgraph} from './verify-relative-anchored-cocycle.mjs';
import {addShortPathParity} from './short-path-parity.mjs';
import {solve} from './verify-relative-short-homology.mjs';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
const K=T=>T.slice().sort((a,b)=>a-b).join(',');
const S=testedScaffold(4,2), R=nodeCollective(S,{limit:0,rad:process.argv.includes("--rad3")?3:40,match:true}), n=S.T.length;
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
const root=fs.mkdtempSync(path.join(os.tmpdir(),'port-mini-')), file=path.join(root,'run.cnf'),proof=path.join(root,'proof.drat');
const active=new Map(R.edgeMap), learned=new Set();
function sat(){
 fs.writeFileSync(file,"p cnf "+R.vars+" "+C.length+"\n"+C.map(q=>q.join(" ")+" 0").join("\n")+"\n");
 const z=spawnSync('cadical',['-q',file,proof],{encoding:'utf8',timeout:90000,maxBuffer:10_000_000});
 if(z.status===20){
  const t=spawnSync('drat-trim',[file,proof,'-q'],{encoding:'utf8',timeout:50000});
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
const cycles=[{"pair":[1,3],"ts":[15,16,18,21],"e":["15,16","16,18","15,21","18,21"]},{"pair":[4,5],"ts":[13,14,25,34],"e":["13,14","14,25","13,34","25,34"]},{"pair":[2,6],"ts":[12,24,26,37],"e":["12,24","24,26","12,37","26,37"]},{"pair":[1,3],"ts":[15,16,21,22],"e":["15,16","15,21","16,22","21,22"]},{"pair":[4,5],"ts":[14,17,25,33],"e":["14,25","17,25","14,33","17,33"]},{"pair":[2,6],"ts":[11,12,24,38],"e":["11,12","12,24","11,38","24,38"]},{"pair":[1,3],"ts":[16,18,22,39],"e":["16,18","16,22","18,39","22,39"]},{"pair":[4,5],"ts":[13,14,33,34],"e":["13,14","14,33","13,34","33,34"]},{"pair":[2,6],"ts":[11,12,37,38],"e":["11,12","12,37","11,38","37,38"]}];
function carrierFourCycles(A,Y,n,allPairs=true){
 const M=new Map(A.edgeMap),N=Array.from({length:n},()=>[]),B=pgraph(new Map(A.ports),n).B;
 for(const [k]of M){const [u,v]=k.split(',').map(Number);N[u].push(v);N[v].push(u);}
 const K=(u,v)=>u<v?u+','+v:v+','+u,F=[];
 for(let a=0;a<n;a++)for(const b of N[a])if(b>a)for(const d of N[a])if(d>b)for(const c of N[b])if(c>a&&c!==d&&M.has(K(c,d))){
  const U=[a,b,c,d],E=[K(a,b),K(b,c),K(c,d),K(d,a)];
  F.push({U,E});
 }
 const marked=B.map(Q=>new Set(Q.flatMap(f=>f.split(',').map(Number))));
 let added=0;
 for(const {U,E} of F)for(let b=0;b<7;b++)for(let a=0;a<b;a++)if((allPairs||[[1,3],[4,5],[2,6]].some(([i,j])=>a===i&&b===j))&&U.every(t=>!marked[t].size||marked[t].has(a)&&marked[t].has(b))){
  if(U.some(t=>B[t].some(f=>{const z=f.split(',').map(Number);return z.includes(a)&&z.includes(b); })))continue;
  A.cs.push(E.map(k=>-M.get(k)).concat(U.flatMap(t=>[-Y[t][a],-Y[t][b]])));added++;
 }
 return {cycles:F.length,added};
}

const narrow=nodeCollective(S,{limit:0,rad:2,match:true}),dY=addBoundaryGeometry(narrow,n),dx=new Map(narrow.edgeMap);
const before=narrow.cs.length;
narrow.cs.push(...cycles.map(({pair,ts,e})=>e.map(k=>-dx.get(k)).concat(ts.flatMap(t=>pair.map(j=>-dY[t][j])))));
carrierFourCycles(narrow,dY,n,false);
const eBacking=new Map(narrow.edgeMap.map(([k,v])=>[v,k])), yBacking=new Map(dY.flatMap((A,t)=>A.map((x,j)=>[x,[t,j]])));
for(const i of [0,3,4,6,2210,3130,3326,3899,3908,4160,4169,4401,4759,6281,6401,6845,7078,7084,7498,7522,7606,8116,8133,8134,8136,8137,8205,8206,8208,8209,8263,8322,8323,9069,9238,9709,9768,9769,10455,10456,10542,10543,10585,10866,10872,11121,11142,11196,11198,11217,11218,11556,11586,11667,11670,11822,11849,12696,12789,12852,12915,13293,13407,13509,13635,14301,14325,14979,15244,16003,16014,17649,18661,19259,19596,19803,19805,20215,21508]){
 C.push(narrow.cs[before+i].map(l=>{const x=-l;if(eBacking.has(x))return -active.get(eBacking.get(x));const [t,j]=yBacking.get(x);return -y[t][j];}));
}
C.push(...['17,25','1,27','9,27','10,27','11,28','12,28','20,28','26,28','22,31','10,32','31,32'].map(k=>[active.get(k)]));
console.log('short-path parity',addShortPathParity({edgeMap:R.edgeMap,lambda,n,clauses:C,fresh}));
const G=addBoundaryGeometry(R,n);
for(let t=0;t<n;t++)for(let j=0;j<7;j++)C.push([-y[t][j],G[t][j]],[y[t][j],-G[t][j]]);

if(process.argv.includes("--edge-13-35")){
const old=new Set([...S.F.values()].filter(A=>A.length===2).map(A=>K(A.map(x=>x[0])))),oldLabels=[...lambda].filter(([k])=>old.has(k)).map(([,v])=>v);
for(const v of oldLabels)C.push([-v]);

const u=13,v=35,key='13,35';
if(old.has(key)||!active.has(key))throw Error('not a new edge');
C.push([active.get(key)],[lambda.get(key)]);
const witness=new Map(oldLabels.map(x=>[x,fresh()]));
for(const [k,l]of lambda)if(old.has(k))C.push([-witness.get(l),active.get(k)]);
for(let t=0;t<n;t++){
 const T=[...lambda].filter(([k])=>old.has(k)&&k.split(',').map(Number).includes(t)).map(([,x])=>witness.get(x));
 const odd=t===u||t===v;
 if(!T.length){if(odd)C.push([]);continue;}
 let a=T[0];for(const b of T.slice(1)){const z=fresh();C.push([-a,-b,-z],[-a,b,z],[a,-b,z],[a,b,-z]);a=z;}
 C.push([odd?a:-a]);
}
const out=sat();console.log('fixed edge 13,35 with old path',out.status,out.verified??null);
process.exit(out.status===20&&out.verified?0:1);
}
function enumerateOldCircuits(){
const S=testedScaffold(4,3),Q=nodeCollective(S,{limit:0,rad:40,match:true}),M=new Map(Q.edgeMap),N=S.T.length,A=S.A.filter((_,i)=>i%4===0).map(v=>v/4),K=(u,v)=>u<v?u+','+v:v+','+u,rot=k=>K(...k.split(',').map(i=>A[+i]));
const L=S.T.map(()=>[]),P=S.T.map(()=>0),orig=new Set(),support=['17,25','1,27','9,27','10,27','11,28','12,28','20,28','26,28','22,31','10,32','31,32'].flatMap(k=>[k,rot(k),rot(rot(k))]);
for(const x of S.F.values()){if(x.length===1)P[x[0][0]]++;else{const [[u],[v]]=x;L[u].push(v);L[v].push(u);orig.add(K(u,v));}}

const capacity=P.map(x=>4-x),active=new Set(),deg=P.map(()=>0);const orb=k=>[...new Set([k,rot(k),rot(rot(k))])];
for(const e of support){if(active.has(e))continue;active.add(e);for(const u of e.split(',').map(Number))deg[u]++;}
function add(k){const D=orb(k).filter(e=>!active.has(e));const U=new Map();for(const e of D)for(const u of e.split(',').map(Number))U.set(u,(U.get(u)??0)+1);
if(D.some(e=>!M.has(e))||[...U].some(([u,j])=>deg[u]+j>capacity[u]))return null;
for(const e of D)active.add(e);for(const [u,j]of U)deg[u]+=j;return {D,U};}
function drop({D,U}){for(const e of D)active.delete(e);for(const [u,j]of U)deg[u]-=j;}
let steps=0,capped=false;const stats={},long=[];
function rank(C){
 const X=Array.from({length:N},()=>[]),Z=new Map();
 for(const e of active){const [u,v]=e.split(',').map(Number);X[u].push(v);X[v].push(u);Z.set(e,1n<<BigInt(Z.size));}
 const B=[];function red(x,ins=false){while(x){const j=x.toString(2).length-1;if(!B[j]){if(ins)B[j]=x;return x;}x^=B[j];}return 0n;}
 for(let r=0;r<N;r++)(function go(D,w){const u=D.at(-1);
 if(D.length>=3&&X[u].includes(r)){red(w^Z.get(K(u,r)),true);return;}
 if(D.length===6)return;for(const v of X[u])if(v>r&&!D.includes(v))go([...D,v],w^Z.get(K(u,v)));})([r],0n);
 return red(C.reduce((m,u,i)=>m^Z.get(K(u,C[(i+1)%C.length])),0n))!==0n;
}
for(let r=0;r<N;r++)(function go(C){
 if(++steps>250000){capped=true;return;}
 const u=C.at(-1);
 if(C.length>=3&&L[u].includes(r)&&C[1]<u){
  const t=add(K(u,r));if(t){
   const I=stats[C.length]??=[0,0];I[0]++;
   if(C.length>=7&&rank(C)){I[1]++;long.push(C);}
   drop(t);
  }
 }
 for(const v of L[u])if(!capped&&v>r&&!C.includes(v)){const T=add(K(u,v));if(T){go([...C,v]);drop(T);}}
})([r]);

if(capped||long.length!==639||steps!==52874)throw Error('incomplete baseline census');return long;
}
const all=enumerateOldCircuits(), yes=[];
for(const D of all){
 const E=D.map((u,i)=>K([u,D[(i+1)%D.length]]));if(E.some(e=>!active.has(e)))continue;
 const b=fresh();yes.push([b,D]);for(const e of E)C.push([-b,active.get(e)]);
 let w=lambda.get(E[0]);for(const e of E.slice(1)){const l=lambda.get(e),z=fresh();C.push([-b,-w,-l,-z],[-b,-w,l,z],[-b,w,-l,z],[-b,w,l,-z]);w=z;}
 C.push([-b,w]);
}
C.push(yes.map(z=>z[0]));
console.log('explicit old-edge cycle branches',yes.length,R.vars,C.length);
const val=sat();console.log('baseline parity verdict',val.status,val.verified??null);
if(val.status===10){const F0=new Map(F);for(const [k,x]of R.edgeMap)if(val.literals[x]>0)F0.set('e'+k,k.split(',').map(v=>[+v]));const P=pgraph(F0,n);console.log('explicit baseline candidate '+JSON.stringify({yes:yes.filter(([i])=>val.literals[i]>0),verdict:solve(P,{pathCap:65000,cspCap:100000}),P}));}

if(val.status!==20||!val.verified)process.exitCode=1;
