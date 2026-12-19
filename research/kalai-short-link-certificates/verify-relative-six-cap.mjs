import assert from 'node:assert/strict';
import {props} from './verify-solid-torus-rotation-calibration.mjs';
import {solve} from './verify-relative-short-homology.mjs';
import {doubleSurgery} from './verify-relative-four-cut-reduction.mjs';
function capSix(P,I) {
 const n=P.L.length,Q=new Set(I),O=Array.from({length:n},(_,i)=>i).filter(i=>!Q.has(i)),idx=new Map(O.map((u,i)=>[u,i]));
 const ports=I.flatMap(u=>[...P.L[u].filter(v=>!Q.has(v)).map(v=>({v:idx.get(v)})),...P.B[u].map(p=>({p}))]);
 assert.equal(ports.length,6);
 let variants=[];
 for(let j=1;j<6;j++)for(let k=j+1;k<6;k++){
  const A=[0,j,k],B=[0,1,2,3,4,5].filter(v=>!A.includes(v));
  for(const b of B)for(const c of B.filter(v=>v!==b)){
   const order=[...A,b,c,...B.filter(v=>v!==b&&v!==c)];
   const L=O.map(u=>P.L[u].filter(v=>!Q.has(v)).map(v=>idx.get(v))).concat(Array.from({length:6},()=>[])), F=O.map(i=>P.B[i].slice()).concat(Array.from({length:6},()=>[])),m=O.length;
   for(let i=0;i<6;i++){
    const side=i<3?0:3;
    L[m+i]=[...Array.from({length:3},(_,j)=>m+side+j).filter(j=>j!==m+i),m+(i+3)%6];
    const {v,p}=ports[order[i]];
    if(p===undefined){L[m+i].push(v);L[v].push(m+i);}else F[m+i].push(p);
   }
   variants.push({L,B:F});
  }
 }
 assert.equal(variants.length,60);
 return variants;
}

const P=doubleSurgery(8,8), I=Array.from({length:P.L.length-5},(_,i)=>i+5);
const baseline=props(Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7]));
assert.equal(solve(P).verdict,'cap');
const stats={}, classes=new Set();
for(const G of capSix(P,I)){
 const r=solve(G);
 assert(!['cap','rank-cap','disconnected'].includes(r.verdict));
 stats[r.verdict]=(stats[r.verdict]||0)+1;
 for(const [c]of r.classes??[])classes.add(c);
}
assert.deepEqual(stats,{'no-path':59,'class-obstruction':1});
assert.deepEqual([...classes],solve(baseline).classes.map(([c])=>c));
console.log({boundaryClasses:[...classes],stats});
