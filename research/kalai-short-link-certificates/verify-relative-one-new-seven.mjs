import fs from 'node:fs';import os from 'node:os';import path from 'node:path';import {spawnSync} from 'node:child_process';import {addBoundaryGeometry} from './verify-relative-orbit-guard.mjs';
import {testedScaffold,nodeCollective} from './verify-relative-anchored-cocycle.mjs';
const S=testedScaffold(4,3),Q=nodeCollective(S,{limit:0,rad:40,match:true}),M=new Map(Q.edgeMap),N=S.T.length,A=S.A.filter((_,i)=>i%4===0).map(v=>v/4),K=(u,v)=>u<v?u+','+v:v+','+u,rot=k=>K(...k.split(',').map(i=>A[+i]));
const L=S.T.map(()=>[]),P=S.T.map(()=>0),orig=new Set(),support=['17,25','1,27','9,27','10,27','11,28','12,28','20,28','26,28','22,31','10,32','31,32'].flatMap(k=>[k,rot(k),rot(rot(k))]);
for(const x of S.F.values()){if(x.length===1)P[x[0][0]]++;else{const [[u],[v]]=x;L[u].push(v);L[v].push(u);orig.add(K(u,v));}}

const capacity=P.map(x=>4-x),active=new Set(),deg=P.map(()=>0);const orb=k=>[...new Set([k,rot(k),rot(rot(k))])];
for(const e of support){if(active.has(e))continue;active.add(e);for(const u of e.split(',').map(Number))deg[u]++;}
function add(k){const D=orb(k).filter(e=>!active.has(e));const U=new Map();for(const e of D)for(const u of e.split(',').map(Number))U.set(u,(U.get(u)??0)+1);
if(D.some(e=>!M.has(e))||[...U].some(([u,j])=>deg[u]+j>capacity[u]))return null;
for(const e of D)active.add(e);for(const [u,j]of U)deg[u]+=j;return {D,U};}
function drop({D,U}){for(const e of D)active.delete(e);for(const [u,j]of U)deg[u]-=j;}
let steps=0,capped=false;const stats={},long=[];let blocked=0;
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
 if(++steps>1000000){capped=true;return;}
 const u=C.at(-1);
 if(C.length===7&&u>r&&!orig.has(K(u,r))&&M.has(K(u,r))){
  const t=add(K(u,r));if(t){
   const I=stats[C.length]??=[0,0];I[0]++;
   if(rank(C)){
    const D=new Set(C), touch=P.map(()=>0);let hit=false;
    for(const k of active){const [a,b]=k.split(',').map(Number);if(D.has(a)!==D.has(b)){const w=D.has(a)?b:a;if(++touch[w]>=2)hit=true;}}
    if(hit)blocked++;else{I[1]++;long.push(C);}
   }
   drop(t);
  }
 }
 for(const v of L[u])if(C.length<7&&!capped&&!C.includes(v)){const T=add(K(u,v));if(T){go([...C,v]);drop(T);}}
})([r]);
if(capped||steps!==7924||stats[7][0]!==710||blocked!==396||long.length!==54)throw Error('baseline census mismatch');
const Y=addBoundaryGeometry(Q,N),act=A,base=Q.cs;const root=fs.mkdtempSync(path.join(os.tmpdir(),'kalai-one-new-seven-')),f=path.join(root,'case.cnf'),p=f+'.drat';
const loops=long,req=['17,25','1,27','9,27','10,27','11,28','12,28','20,28','26,28','22,31','10,32','31,32'];
const sel=[];
for(const C of loops){
 const q=++Q.vars;sel.push([q,C]);
 const slots=Array.from({length:7},()=>Array.from({length:7},()=>++Q.vars));
 for(let a=0;a<7;a++)for(let j=0;j<7;j++)for(let i=0;i<j;i++){base.push([-q,-slots[a][i],-slots[a][j]],[-q,-slots[i][a],-slots[j][a]]);}
 for(let i=0;i<7;i++)for(let a=0;a<7;a++){
  const W=Array.from({length:4},(_,r)=>slots[a][(i+r)%7]),v=Y[C[i]][a];
  base.push([-q,-v,...W]);for(const x of W)base.push([-q,-x,v]);
 }
 if(process.argv.includes("--outer"))for(let t=0;t<S.T.length;t++)if(!C.includes(t)){
  const carried=Array.from({length:7},()=>++Q.vars);
  for(let a=0;a<7;a++)for(let j=0;j<7;j++){
   base.push([-q,-slots[a][j],-carried[j],Y[t][a]],[-q,-slots[a][j],carried[j],-Y[t][a]]);
  }
  for(let i=0;i<7;i++){
   const W=Array.from({length:4},(_,j)=>carried[(i+j)%7]),e=M.get(K(t,C[i]));
   base.push([-q,...W.map(x=>-x)]);
   for(let j=0;j<4;j++){
    const sub=W.filter((_,r)=>r!==j);
    base.push([-q,...sub.map(x=>-x),...(e?[e]:[])]);
   }
   if(e)for(let j=0;j<4;j++)for(let k=0;k<j;k++)base.push([-q,-e,W[j],W[k]]);
  }
 }
 let D=C;for(let r=0;r<3;r++){
 for(let i=0;i<7;i++){
  base.push([-q,M.get(K(D[i],D[(i+1)%7]))]);
  for(let j=i+1;j<7;j++)if(j!==i+1&&!(i===0&&j===6)){const x=M.get(K(D[i],D[j]));if(x)base.push([-q,-x]);}
 }
 for(let u=0;u<S.T.length;u++)if(!D.includes(u)){
  const W=D.map(v=>M.get(K(u,v))).filter(Boolean);
  for(let i=0;i<W.length;i++)for(let j=0;j<i;j++)base.push([-q,-W[i],-W[j]]);
 }
 D=D.map(u=>act[u]);
 }
}
base.push(sel.map(([q])=>q));const CC=base.concat(req.map(k=>[M.get(k)]));
fs.writeFileSync(f,'p cnf '+Q.vars+' '+CC.length+'\n'+CC.map(z=>z.join(' ')+' 0').join('\n')+'\n');
const z=spawnSync('cadical',['-q','--modelalllits=true',f,p],{encoding:'utf8',timeout:45000,maxBuffer:8000000});
if(z.status===20){const c=spawnSync('drat-trim',[f,p,'-q'],{encoding:'utf8',timeout:30000});if(c.status||!/VERIFIED/.test(c.stdout??''))throw Error('DRAT');}
if(z.status===10){const V=new Set(z.stdout.split('\n').filter(l=>l.startsWith('v ')).flatMap(l=>l.slice(2).trim().split(/\s+/).map(Number).filter(Boolean)));if(!CC.every(cl=>cl.some(x=>V.has(x))))throw Error('model');console.log('one-new 7 selected '+JSON.stringify(sel.filter(([q])=>V.has(q)).map(([,C])=>C)));}
console.log('7-edge circuit with one new edge: '+z.status);if(z.status!==20)process.exitCode=1;

