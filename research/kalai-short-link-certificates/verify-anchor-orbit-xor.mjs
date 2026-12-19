import assert from 'node:assert/strict';
import {testedScaffold} from './verify-relative-anchored-cocycle.mjs';
const orbit=[
 [12,22,17,29,30,20,28,26],
 [14,37,39,27,28,20,35,17],
 [16,25,26,36,35,20,30,39]
];
const cap=[
 [12,22,17,35,36,26],
 [17,29,30,20,35],
 [20,28,26,36,35]
];
const K=(a,b)=>a<b?a+','+b:b+','+a;
const edges=C=>C.map((a,i)=>K(a,C[(i+1)%C.length]));
const S=testedScaffold(4,2),A=S.A.filter((_,i)=>i%4===0).map(v=>v/4);
for(let j=0;j<3;j++)assert.deepEqual(orbit[j].map(a=>A[a]),orbit[(j+1)%3]);
const union=new Set(orbit.flatMap(edges)), sum=new Set();
for(const C of cap){
 assert(C.length<=6&&C.length>=3&&new Set(C).size===C.length);
 for(const k of edges(C)){
  assert(union.has(k));
  if(sum.has(k))sum.delete(k);else sum.add(k);
 }
}
assert.deepEqual([...sum].sort(),edges(orbit[0]).sort());
console.log('orbit-only XOR of circuits of lengths 6, 5, 5 verified');
