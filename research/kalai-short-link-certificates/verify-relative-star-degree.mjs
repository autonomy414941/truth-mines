import assert from 'node:assert/strict';
import fs from 'node:fs';
import {solve} from './verify-relative-short-homology.mjs';
const P=JSON.parse(fs.readFileSync(new URL('./calibrated-40-port-survivor.json',import.meta.url),'utf8'));
const A=P.A, rotate=k=>k.split(',').map(Number).map(a=>2*a%7).sort((a,b)=>a-b).join(',');
assert.equal(new Set(A).size,P.L.length);
for(let i=0;i<A.length;i++){
 assert.equal(A[A[A[i]]],i);
 assert(P.L[i].every(j=>P.L[A[i]].includes(A[j])));
 assert(P.B[i].every(k=>P.B[A[i]].includes(rotate(k))));
}
const weak=solve(P,{starDegree:false}),strong=solve(P);
assert.equal(weak.verdict,'survivor');assert.equal(weak.rank,6);assert.equal(weak.contained,1);assert.equal(weak.classes.length,3);
assert.equal(strong.verdict,'no-path');assert.equal(strong.contained,0);
console.log({weak,strong});
