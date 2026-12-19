// Finite corroboration of the cap construction for every collision
// subset in 30 reproducibly generated 12-vertex stacked balls.
import assert from 'node:assert/strict';
const key = t => [...t].sort((a,b)=>a-b).join(',');
const vertices = f => f.split(',').map(Number);
function incidence(T) {
  const result=new Map();
  for(const [i,t] of T.entries()) for(const [j] of t.entries()) {
    const f=key(t.filter((_,p)=>p!==j));
    (result.get(f)??result.set(f,[]).get(f)).push(i);
  }
  return [...result];
}
const boundary=I=>I.filter(([,on])=>on.length===1).map(([f])=>f).sort();
let checked=0;
for(let seed=1;seed<=30;seed++) {
  let s=seed;
  const rand=n=>(s=(Math.imul(s,1664525)+1013904223)>>>0)%n;
  const initial=[[0,1,2,3]];
  for(let v=4;v<12;v++){
    const faces=boundary(incidence(initial));
    initial.push([...vertices(faces[rand(faces.length)]),v]);
  }
  const base=incidence(initial);
  const interior=base.filter(([,on])=>on.length===2).map(([f])=>f);
  for(let mask=0; mask<(1<<interior.length); mask++){
    const chosen=interior.filter((_,i)=>(mask>>i)&1);
    let T=[...initial];
    const inserted=[];
    for(const f of chosen) {
      const [i,j]=new Map(incidence(T)).get(f);
      const a=vertices(f),[u,v]=[i,j].map(h=>T[h].find(x=>!a.includes(x)));
      assert.notEqual(u,v);
      assert(!T.some(t=>t.includes(u)&&t.includes(v)));
      T=T.filter((_,h)=>h!==i&&h!==j).concat(a.map((_,h)=>[u,v,...a.filter((_,p)=>h!==p)]));
      inserted.push([u,v]);
    }
    assert.equal(new Set(T.map(key)).size,T.length);
    const I=incidence(T);
    assert(I.every(([,on])=>on.length<=2));
    assert.deepEqual(boundary(I),boundary(base));
    assert.equal(T.length,initial.length+chosen.length);
    for(const [f,on] of I) if(on.length===2){
      assert(!chosen.includes(f));
      assert(interior.includes(f)||inserted.some(e=>e.every(v=>vertices(f).includes(v))));
    }
    checked++;
  }
}
console.log(JSON.stringify({checked}));
