// Grid solid tori D^2 x S^1, glued by swapping meridian and longitude.
// Cone each cube boundary's face triangulation, then replace every matched
// pair of cone tetrahedra by a twice-punctured cross-polytope ball.
import fs from 'node:fs';
import assert from 'node:assert/strict';

const r=+process.argv[2],out=process.argv[3];
assert(Number.isInteger(r)&&r>0&&r<=3);
const k=4*r;
let next=0;
const names=new Map(),squareDiag=new Map();
const key=a=>[...a].sort((a,b)=>a-b).join(',');
function per(x,y) {
  if(y===0)return x;
  if(x===r)return r+y;
  if(y===r)return 3*r-x;
  if(x===0)return (4*r-y)%k;
  return null;
}
function vertex(side,x,y,z){
  z%=k;
  const t=per(x,y),name=t===null?`i:${side},${x},${y},${z}`:side?`b:${z},${t}`:`b:${t},${z}`;
  if(!names.has(name))names.set(name,next++);
  return names.get(name);
}
const bitId=a=>a[0]+2*a[1]+4*a[2];
const output=[];
let diagonalPairs=0;
for(let side=0;side<2;side++)for(let x=0;x<r;x++)for(let y=0;y<r;y++)for(let z=0;z<k;z++){
  const C=Array.from({length:8},(_,i)=>vertex(side,x+(i&1),y+((i>>1)&1),z+((i>>2)&1)));
  assert.equal(new Set(C).size,8);
  const B=[], diag=new Set();
  const localShift=(x+y+z)&1;
  for(let j=0;j<3;j++)for(const bit of [0,1]){
    const [a,b]=[0,1,2].filter(i=>i!==j);
    const Q=[[0,0],[1,0],[1,1],[0,1]].map(([u,v])=>{
      const E=[];E[j]=bit;E[a]=u;E[b]=v;return C[bitId(E)];
    });
    const hash=key(Q);
    const desired=j===0?(bit^localShift):j===1?(bit^localShift^1):((x+y)&1);
    if(!squareDiag.has(hash))squareDiag.set(hash,key([Q[desired],Q[desired+2]]));
    const h=squareDiag.get(hash), i=key([Q[0],Q[2]])===h?0:1;
    const A=Q.slice(i).concat(Q.slice(0,i));
    assert.equal(h,key([A[0],A[2]]));
    B.push([A[0],A[1],A[2]],[A[0],A[2],A[3]]);diag.add(h);
  }
  const center=next++, G=B.map(()=>[]);
  for(const [i,f]of B.entries())for(const [j,g]of B.entries())if(i<j){
    const e=f.filter(v=>g.includes(v));
    if(e.length===2){
      const cost=Number(diag.has(key(e)));
      G[i].push([j,cost]);G[j].push([i,cost]);
    }
  }
  assert(G.every(a=>a.length===3));
  const memo=new Map([[0,{cost:0,pairs:[]}]]);
  function match(m){
    if(memo.has(m))return memo.get(m);
    const i=31-Math.clz32(m&-m);
    let best=null;
    for(const [j,c]of G[i])if((m>>j)&1){
      const s=match(m^(1<<i)^(1<<j));
      if(s&&(!best||s.cost+c<best.cost))best={cost:s.cost+c,pairs:[[i,j],...s.pairs]};
    }
    memo.set(m,best);return best;
  }
  const M=match((1<<12)-1);assert(M);diagonalPairs+=M.cost;
  for(const [i,j]of M.pairs){
    const f=B[i],g=B[j],e=f.filter(v=>g.includes(v));
    const base=[center,...e],u=f.find(v=>!e.includes(v)),v=g.find(v=>!e.includes(v));
    const map=[u,v,...base.flatMap(x=>[x,next++])];
    for(let p=2;p<16;p++)output.push(Array.from({length:4},(_,l)=>map[2*l+((p>>l)&1)]));
  }
}
assert.equal(output.length,84*2*r*r*k);
assert.equal(new Set(output.map(key)).size,output.length);
fs.writeFileSync(out,output.map(t=>t.join(' ')).join('\n')+'\n');
console.log(JSON.stringify({facets:output.length,vertices:next,diagonalPairs,gluing:'meridian-longitude'}));
