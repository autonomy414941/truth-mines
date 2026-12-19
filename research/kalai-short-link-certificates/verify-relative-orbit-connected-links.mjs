import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {addBoundaryGeometry} from './verify-relative-orbit-guard.mjs';
import {testedScaffold,nodeCollective,pgraph} from './verify-relative-anchored-cocycle.mjs';
const support=['17,25','1,27','9,27','10,27','11,28','12,28','20,28','26,28','22,31','10,32','31,32'];
const cycles=[{"pair":[1,3],"ts":[15,16,18,21],"e":["15,16","16,18","15,21","18,21"]},{"pair":[4,5],"ts":[13,14,25,34],"e":["13,14","14,25","13,34","25,34"]},{"pair":[2,6],"ts":[12,24,26,37],"e":["12,24","24,26","12,37","26,37"]},{"pair":[1,3],"ts":[15,16,21,22],"e":["15,16","15,21","16,22","21,22"]},{"pair":[4,5],"ts":[14,17,25,33],"e":["14,25","17,25","14,33","17,33"]},{"pair":[2,6],"ts":[11,12,24,38],"e":["11,12","12,24","11,38","24,38"]},{"pair":[1,3],"ts":[16,18,22,39],"e":["16,18","16,22","18,39","22,39"]},{"pair":[4,5],"ts":[13,14,33,34],"e":["13,14","14,33","13,34","33,34"]},{"pair":[2,6],"ts":[11,12,37,38],"e":["11,12","12,37","11,38","37,38"]}];
const S=testedScaffold(4,2);
const limit=process.argv.includes("--uncapped")?0:process.argv.includes("--cap44")?44:process.argv.includes("--cap43")?43:process.argv.includes("--cap42")?42:process.argv.includes("--cap41")?41:process.argv.includes("--cap40")?40:39;
const Q=nodeCollective(S,{limit,rad:2,match:true}),M=new Map(Q.edgeMap),Y=addBoundaryGeometry(Q,S.T.length);
const B=pgraph(new Map(Q.ports),S.T.length).B;
function active(k){const v=M.get(k);assert(Number.isInteger(v)&&v>0);return v;}
Q.cs.push(...support.map(k=>[active(k)]));
for(const {pair,ts,e} of cycles){
 const [a,b]=pair;
 assert(0<=a&&a<b&&b<7);
 assert.equal(new Set(ts).size,4);
 assert.equal(new Set(e).size,4);
 const G=new Map(ts.map(t=>[t,[]]));
 for(const k of e){
  const [u,v]=k.split(',').map(Number);
  assert(u<v&&G.has(u)&&G.has(v));
  G.get(u).push(v);G.get(v).push(u);
 }
 assert(ts.every(t=>G.get(t).length===2));
 const seen=new Set([ts[0]]);for(const t of seen)for(const v of G.get(t))seen.add(v);
 assert.equal(seen.size,4);
 for(const t of ts)assert(B[t]?.every(f=>!pair.every(x=>f.split(',').map(Number).includes(x))));
 // If the four adjacencies and all eight incidences hold, these tets
 // would give a cycle in the link of the marked boundary edge.
 Q.cs.push([...e.map(k=>-active(k)),...ts.flatMap(t=>[-Y[t][a],-Y[t][b]])]);
}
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

if(limit===0||limit>=41){
 const first=Q.cs.length-cycles.length;
 assert.equal(carrierFourCycles(Q,Y,S.T.length,false).added,21960);
 // Indices in the deterministic sequence of nine seed guards followed by
 // the eligible orbit of four-cycle guards. The reduced CNF is re-solved.
 const keep=new Set([0,3,4,6,2210,3130,3326,3899,3908,4160,4169,4401,4759,6281,6401,6845,7078,7084,7498,7522,7606,8116,8133,8134,8136,8137,8205,8206,8208,8209,8263,8322,8323,9069,9238,9709,9768,9769,10455,10456,10542,10543,10585,10866,10872,11121,11142,11196,11198,11217,11218,11556,11586,11667,11670,11822,11849,12696,12789,12852,12915,13293,13407,13509,13635,14301,14325,14979,15244,16003,16014,17649,18661,19259,19596,19803,19805,20215,21508]);
 const reduced=Q.cs.splice(first).filter((_,i)=>keep.has(i));
 assert.equal(reduced.length,79);
 Q.cs.push(...reduced);
}
const d=fs.mkdtempSync(path.join(os.tmpdir(),'kalai-nine-link-cuts-'));
const f=path.join(d,'result.cnf'),p=path.join(d,'result.drat');
fs.writeFileSync(f,'p cnf '+Q.vars+' '+Q.cs.length+'\n'+Q.cs.map(z=>z.join(' ')+' 0').join('\n')+'\n');
const a=spawnSync('cadical',['-q',f,p],{encoding:'utf8',timeout:90000});
assert.equal(a.status,20,String(a.error??a.stderr));
const c=spawnSync('drat-trim',[f,p,'-q'],{encoding:'utf8',timeout:65000});
assert.equal(c.status,0);
assert.match(c.stdout,/VERIFIED/);
console.log((limit===0?'uncapped':limit+'-deletion')+' support with marked-link cycle cuts: DRAT verified');
