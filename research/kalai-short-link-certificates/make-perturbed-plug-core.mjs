import fs from 'node:fs';
import assert from 'node:assert/strict';
const [source,out,arg]=process.argv.slice(2);
let seed=+(arg??17);
const random=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;};
const key=a=>[...a].sort((a,b)=>a-b).join(',');
const sets=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),n-1).map(b=>[x,...b]));
let T=fs.readFileSync(source,'utf8').trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const caps=Array.from({length:16},(_,i)=>Array.from({length:4},(_,j)=>2*j+((i>>j)&1)));
const G=caps.map((a,i)=>caps.flatMap((b,j)=>i!==j&&a.filter(v=>b.includes(v)).length===3?[j]:[]));
const visit=m=>{
  if(!m)return [];
  const i=31-Math.clz32(m&-m);
  for(const j of G[i].filter(j=>(m>>j)&1).map(j=>[j,random()]).sort((a,b)=>a[1]-b[1]).map(([j])=>j)){
    const r=visit(m^(1<<i)^(1<<j));
    if(r)return [[i,j],...r];
  }
  return null;
};
const M=visit((1<<16)-1);assert(M);
const portals=M.map(([i,j])=>caps[i].filter(v=>caps[j].includes(v)));
function flip(face){
  const on=T.map((t,i)=>face.every(v=>t.includes(v))?i:-1).filter(i=>i>=0);
  assert.equal(on.length,2);
  const [u,v]=on.map(i=>T[i].find(x=>!face.includes(x)));
  assert(!T.some(t=>t.includes(u)&&t.includes(v)));
  const killed=new Set(on);
  T=T.filter((_,i)=>!killed.has(i)).concat(sets(face,2).map(e=>[u,v,...e]));
}
for(const f of portals)flip(f);
fs.writeFileSync(out,T.map(t=>t.join(' ')).join('\n')+'\n');
