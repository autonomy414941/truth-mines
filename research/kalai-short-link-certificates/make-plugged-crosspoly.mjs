import fs from 'node:fs';
import assert from 'node:assert/strict';
const out=process.argv[2],mode=process.argv[3]??'single';
const T=Array.from({length:16},(_,i)=>Array.from({length:4},(_,j)=>2*j+((i>>j)&1)));
let next=8;
const result=[];
if(mode==='single') {
  for(const t of T){
    const v=t.flatMap(x=>[x,next++]);
    for(let i=1;i<16;i++)result.push(Array.from({length:4},(_,j)=>v[2*j+((i>>j)&1)]));
  }
} else {
  assert.equal(mode,'pair');
  for(let j=0;j<16;j+=2){
    const [u,...base]=T[j],v=T[j+1][0];
    const map=[u,v,...base.flatMap(x=>[x,next++])];
    for(let i=2;i<16;i++)result.push(Array.from({length:4},(_,k)=>map[2*k+((i>>k)&1)]));
  }
}
fs.writeFileSync(out,result.map(t=>t.join(' ')).join('\n')+'\n');
