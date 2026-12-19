import {pathToFileURL} from 'node:url';
// Necessary boundary-carrier equations for the marked seven-vertex torus.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {graph,K} from './verify-relative-cone-sat.mjs';
import {T} from './verify-solid-torus-rotation-calibration.mjs';
import {testedScaffold,nodeCollective,pgraph} from './verify-relative-anchored-cocycle.mjs';

function addBoundaryGeometry(R,n){
 const C=R.cs, fresh=()=>++R.vars, active=new Map(R.edgeMap);
 const F=pgraph(new Map(R.ports),n).B;
 const y=Array.from({length:n},()=>Array.from({length:7},fresh));
 const pair=[];for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)pair.push([a,b]);
 const pairs=Array.from({length:n},()=>pair.map(fresh));
 const star=Array.from({length:n},()=>Array.from({length:7},()=>[]));
 const fan=Array.from({length:n},()=>Array.from({length:21},()=>[]));
 // row[j] means at least j+1 true inputs in the processed prefix.
 // Both directions of the base row and the recurrence are constrained.
 function count(A,d,gate,exact=true){
  let old=null;
  for(const a of A){
   const row=Array.from({length:d+1},fresh);
   C.push([...gate,-a,row[0]]);
   if(!old){C.push([...gate,-row[0],a]);for(let j=1;j<=d;j++)C.push([...gate,-row[j]]);}
   else{
    C.push([...gate,-old[0],row[0]],[...gate,-row[0],a,old[0]]);
    for(let j=1;j<=d;j++)
     C.push([...gate,-old[j],row[j]],[...gate,-a,-old[j-1],row[j]],
            [...gate,-row[j],old[j],a],[...gate,-row[j],old[j],old[j-1]]);
   }
   old=row;
  }
  if(!old){if(exact&&d)C.push(gate);return;}
  if(exact&&d)C.push([...gate,old[d-1]]);
  C.push([...gate,-old[d]]);
 }
 function conjunction(a,W){for(const x of W)C.push([-a,x]);C.push([a,...W.map(x=>-x)]);}
 for(let t=0;t<n;t++){
  const named=new Set(F[t].flatMap(f=>f.split(',').map(Number)));
  if(named.size){for(let a=0;a<7;a++)C.push([named.has(a)?y[t][a]:-y[t][a]]);}
  else count(y[t],3,[],false);
  pair.forEach(([a,b],i)=>conjunction(pairs[t][i],[y[t][a],y[t][b]]));
 }
 for(const [e,w]of R.edgeMap){
  const [u,v]=e.split(',').map(Number);
  for(let a=0;a<7;a++){const b=fresh();conjunction(b,[w,y[u][a],y[v][a]]);star[u][a].push(b);star[v][a].push(b);}
  for(let a=0;a<21;a++){const b=fresh();conjunction(b,[w,pairs[u][a],pairs[v][a]]);fan[u][a].push(b);fan[v][a].push(b);}
 }
 const portContains=(t,A)=>F[t].filter(f=>A.every(x=>f.split(',').map(Number).includes(x))).length;
 for(let t=0;t<n;t++){
  for(let a=0;a<7;a++)count(star[t][a],3-portContains(t,[a]),[-y[t][a]]);
  for(let e=0;e<21;e++)count(fan[t][e],2-portContains(t,pair[e]),[-pairs[t][e]]);
 }
 const boundary=new Map(R.ports.map(([f,[[u]]])=>[f,u]));
 for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)for(let c=b+1;c<7;c++){
  const key=K([a,b,c]),p=boundary.get(key);
  if(p!==undefined){for(let i=0;i<n;i++)if(i!==p)C.push([-y[i][a],-y[i][b],-y[i][c]]);continue;}
  const z=Array.from({length:n},fresh), on=fresh();
  for(let i=0;i<n;i++){
   conjunction(z[i],[y[i][a],y[i][b],y[i][c]]);
   C.push([-z[i],on]);
   for(let j=0;j<i;j++){const w=active.get(K([i,j]));C.push(w?[-z[i],-z[j],w]:[-z[i],-z[j]]);}
  }
  count(z,2,[-on]);
 }
 return y;
}
function fixed(tets){
 const ports=[],edges=[],cs=[];
 for(const [f,Q] of graph(tets).F)if(Q.length===1)ports.push([f,Q]);else{
  edges.push([K(Q.map(x=>x[0])),edges.length+1]);cs.push([edges.length]);
 }
 return {vars:edges.length,cs,edgeMap:edges,ports};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
const allowMore=process.argv.includes('--relaxed-cap');
const base=Array.from({length:7},(_,i)=>Array.from({length:4},(_,j)=>(i+j)%7));
const scratch=fs.mkdtempSync(path.join(os.tmpdir(),'orbit-guard-'));
function run(R,name,expect){
 const f=path.join(scratch,name+'.cnf'),p=path.join(scratch,name+'.drat');
 fs.writeFileSync(f,'p cnf '+R.vars+' '+R.cs.length+'\n'+R.cs.map(a=>a.join(' ')+' 0').join('\n')+'\n');
 const s=spawnSync('cadical',['-q',f,p],{encoding:'utf8',timeout:16000,maxBuffer:2_000_000});
 assert.equal(s.status,expect,name+' '+s.error?.message);
 if(expect===20){
  const q=spawnSync('drat-trim',[f,p,'-q'],{encoding:'utf8',timeout:12000});
  assert.equal(q.status,0); assert.match(q.stdout,/VERIFIED/);
 }
 console.log(name,R.vars,R.cs.length,expect===20?'independently verified UNSAT':'SAT positive control');
}
for(const X of [base,T]){
 const R=fixed(X), Y=addBoundaryGeometry(R,X.length);
 for(let i=0;i<X.length;i++)for(let v=0;v<7;v++)R.cs.push([X[i].includes(v)?Y[i][v]:-Y[i][v]]);
 run(R,'positive-'+X.length,10);
}
const S=testedScaffold(4,2),R=nodeCollective(S,{limit:allowMore?0:32,rad:2,match:true});
addBoundaryGeometry(R,S.T.length);
const guard=['18,24','24,25','27,28','17,29','21,29','28,30','22,31','18,32'];
const a=new Map(R.edgeMap);
if(!allowMore)assert.deepEqual(guard.map(k=>a.get(k)),[107,122,152,157,159,174,186,205]);
R.cs.push(...guard.map(k=>[a.get(k)]));
run(R,'eight-positive-orbits',allowMore?10:20);
if(!allowMore){
 const Q=nodeCollective(S,{limit:32,rad:2,match:true});addBoundaryGeometry(Q,S.T.length);
 const second=[88,108,118,147,157,169,170,173,186,205,214];
 const named=new Map(Q.edgeMap.map(([key,id])=>[id,key]));
 assert(second.every(v=>named.has(v)));
 console.log('eleven-orbit support',JSON.stringify(second.map(v=>named.get(v))));
 Q.cs.push(...second.map(v=>[v]));
 run(Q,'eleven-positive-orbits',20);
}
}
export {addBoundaryGeometry};
