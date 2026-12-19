// Any marked induced triangular prism of tetrahedra must be a
// degree-five vertex star in a closed combinatorial 3-manifold.
import assert from 'node:assert/strict';
const A=[[0,1,2,3],[0,1,3,4],[0,1,4,2]];
const d=(a,b)=>a.filter(x=>b.includes(x)).length;
let normalized=0;
function visit(B,n){
  if(B.length===3){
    normalized++;
    const S=A.concat(B),common=S[0].filter(x=>S.every(t=>t.includes(x)));
    assert.equal(common.length,1);assert.equal(n,6);
    const x=common[0],W=S.map(t=>t.filter(y=>y!==x));
    assert(W.every(t=>t.filter(y=>y>=2&&y<=4).length===2));
    const tops=[1-x,5];
    for(const y of tops)for(const pair of [[2,3],[3,4],[4,2]])
      assert(W.some(t=>[y,...pair].every(v=>t.includes(v))));
    return;
  }
  const i=B.length;
  for(const v of A[i])for(let w=0;w<=n;w++)if(!A[i].includes(w)){
    const t=A[i].filter(x=>x!==v).concat(w);
    if(A.every((u,j)=>j===i?d(t,u)===3:d(t,u)<=2)&&B.every(u=>d(t,u)===3))
      visit(B.concat([t]),n+Number(w===n));
  }
}
visit([],5);
assert.equal(normalized,2);
console.log({normalizedPrismShapes:normalized});

const key=t=>[...t].sort((a,b)=>a-b).join(',');
const choose=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>choose(a.slice(i+1),n-1).map(t=>[x,...t]));
const outer=[0,1].flatMap(a=>[2,3].flatMap(b=>[4,5].map(c=>[a,b,c])));
const initial=outer.map(f=>[6,...f]); // w=6
let outside=initial;
for(const f of [[6,2,4],[6,0,5],[6,1,3]]){
  const two=outside.filter(t=>f.every(x=>t.includes(x)));
  assert.equal(two.length,2);
  const uv=two.map(t=>t.find(x=>!f.includes(x)));
  assert(!outside.some(t=>uv.every(x=>t.includes(x))));
  outside=outside.filter(t=>!two.includes(t)).concat(choose(f,2).map(e=>uv.concat(e)));
}
assert.equal(outside.length,11);
for(const uv of [[0,1],[2,3],[4,5]])assert(outside.some(t=>uv.every(x=>t.includes(x))));
const F=new Map(),whole=outside.concat(outer.map(f=>[7,...f]));
for(const t of whole)for(const f of choose(t,3)){
  const id=key(f);F.set(id,(F.get(id)??0)+1);
}
assert(F.values().every(n=>n===2));
assert.equal(new Set(whole.map(key)).size,19);
console.log({octahedralCapObstructionTetrahedra:19});
