// Exhaust port-graph matches for strict reductions of two bowties
// sharing one arm and otherwise having distinct new vertices.
import assert from 'node:assert/strict';
const k=t=>[...t].sort((a,b)=>a-b).join('');
const C=(a,n)=>n===0?[[]]:a.flatMap((v,i)=>C(a.slice(i+1),n-1).map(r=>[v,...r]));
const S=['0123','0124','0134','0235','1235','0246','1246'].map(t=>[...t].map(Number));
const B=['034','134','025','035','125','135','026','046','126','146'];
const Q=C([0,1,2,3,4,5,6],4), FS=Q.map(t=>C(t,3).map(k));
function incidences(T){
  const F=new Map();
  for(const [i,t] of T.entries())for(const f of C(t,3).map(k))
    (F.get(f)??F.set(f,[]).get(f)).push(i);
  return F;
}
assert.deepEqual([...incidences(S)].filter(([,a])=>a.length===1).map(x=>x[0]).sort(),B.slice().sort());
const map=incidences(Q), seen=new Set(), caps=[];
function visit(I,M){
  const name=I.slice().sort((a,b)=>a-b).join(',');
  if(seen.has(name))return;
  seen.add(name);
  const unsatisfied=B.filter(f=>!M.has(f)).concat([...M].filter(([f,n])=>n===1&&!B.includes(f)).map(x=>x[0]));
  if(!unsatisfied.length){caps.push(I.map(i=>Q[i]));return;}
  if(I.length===6)return;
  const options=unsatisfied.map(f=>map.get(f).filter(i=>!I.includes(i)&&FS[i].every(t=>(M.get(t)??0)<(B.includes(t)?1:2))))
    .sort((a,b)=>a.length-b.length)[0];
  for(const i of options){
    const N=new Map(M);for(const f of FS[i])N.set(f,(N.get(f)??0)+1);
    visit([...I,i],N);
  }
}
visit([],new Map());
assert.equal(caps.length,11);
const E=new Set(S.flatMap(t=>C(t,2).map(k)));
assert.equal(caps.filter(T=>T.flatMap(t=>C(t,2).map(k)).every(e=>E.has(e))).length,4);
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];
function signature(T,b){
  const F=incidences(T);
  let P=B.map((_,i)=>i^((b>>(i>>1))&1));
  if(b&32)P=P.map(i=>i>=8?i-2:i>=6?i+2:i);
  const ports=T.map(()=>[]);
  for(const [i,p] of P.entries())ports[F.get(B[p])[0]].push(i);
  const groups=ports.flatMap((a,i)=>a.length?[[k(a),i]]:[]).sort();
  const unmarked=ports.flatMap((a,i)=>a.length?[]:[i]);
  return perm(unmarked).map(p=>{
    const z=groups.map(g=>g[1]).concat(p);
    const edges=[...F.values()].filter(on=>on.length===2).map(on=>k(on.map(i=>z.indexOf(i)))).sort();
    return JSON.stringify([groups.map(g=>g[0]),edges]);
  }).sort()[0];
}
const reference=new Set(caps.map(t=>signature(t,0)));
let ruledOut=0;
for(let b=0;b<64;b++)if((b&33)&&(b&6)&&(b&24)){
  assert(!caps.some(T=>reference.has(signature(T,b))));
  ruledOut++;
}
assert.equal(ruledOut,27);
console.log({boundaryPorts:B.length,candidateCaps:caps.length,independentTwistAssignmentsRuledOut:ruledOut});
