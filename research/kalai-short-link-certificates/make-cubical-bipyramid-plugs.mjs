// Replace each square-pyramid cell in a suspension of the quadrangulated
// cube surface by a cross-polytope sphere minus two adjacent tetrahedra.
import fs from 'node:fs';
import assert from 'node:assert/strict';
const r=+process.argv[2],out=process.argv[3];
assert(Number.isInteger(r)&&r>0&&r<=12);
let next=2;
const atlas=new Map(),squares=[];
function vertex(x){
  const id=x.join(',');
  if(!atlas.has(id))atlas.set(id,next++);
  return atlas.get(id);
}
for(let k=0;k<3;k++)for(const side of [0,r]){
  const [i,j]=[0,1,2].filter(h=>h!==k);
  for(let a=0;a<r;a++)for(let b=0;b<r;b++){
    let W=[[a,b],[a+1,b],[a+1,b+1],[a,b+1]].map(([u,v])=>{
      const x=[];x[k]=side;x[i]=u;x[j]=v;return vertex(x);
    });
    if((a+b+side+k)%2)W=[W[1],W[2],W[3],W[0]];
    squares.push(W);
  }
}
const T=[];
for(const [a,u,b,v]of squares)for(const apex of [0,1]){
  const map=[u,v,...[a,b,apex].flatMap(x=>[x,next++])];
  for(let k=2;k<16;k++)T.push(Array.from({length:4},(_,j)=>map[2*j+((k>>j)&1)]));
}
assert.equal(T.length,168*r*r);
fs.writeFileSync(out,T.map(t=>t.join(' ')).join('\n')+'\n');
