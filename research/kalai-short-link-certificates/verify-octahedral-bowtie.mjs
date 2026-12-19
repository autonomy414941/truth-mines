import assert from 'node:assert/strict';
const k=t=>t.slice().sort((a,b)=>a-b).join(',');
const C=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>C(a.slice(i+1),n-1).map(t=>[x,...t]));
const U=[0,1,2,3,4,5], Q=C(U,4), outer=new Set([0,1].flatMap(a=>[2,3].flatMap(b=>[4,5].map(c=>k([a,b,c])))));
let count=0;
for(const T of C(Q,5)){
  const F=new Map();
  for(const [i,t] of T.entries())for(const f of C(t,3))
    (F.get(k(f))??F.set(k(f),[]).get(k(f))).push(i);
  if([...F].some(([f,a])=>a.length!==(outer.has(f)?1:2))||[...outer].some(f=>!F.has(f)))continue;
  const G=T.map(()=>[]);
  for(const ids of F.values())if(ids.length===2){const [i,j]=ids;G[i].push(j);G[j].push(i);}
  assert.deepEqual(G.map(x=>x.length).sort(),[2,2,2,2,4]);
  const c=G.findIndex(x=>x.length===4);
  assert(G.every((x,i)=>i===c||x.includes(c)));
  count++;
}
assert.equal(count,6);
const perm = a=>a.length===0?[[]]:a.flatMap((x,i)=>perm(a.filter((_,j)=>j!==i)).map(t=>[x,...t]));
const capPairings=perm([0,1,2,3]).filter(p=>Math.floor(p[0]/2)!==Math.floor(p[1]/2)&&Math.floor(p[2]/2)!==Math.floor(p[3]/2));
assert.equal(capPairings.length,16);
console.log({fiveTetOctahedralFillings:count, capPairings:capPairings.length});

// All four-tet fillings use just one axis, permitting no alternate
// small-cap synchronization when both independent arm assignments change.
const caps=[];
for(const T of C(Q,4)){
  const F=new Map();
  for(const [i,t] of T.entries())for(const f of C(t,3))
    (F.get(k(f))??F.set(k(f),[]).get(k(f))).push(i);
  if([...F].some(([f,a])=>a.length!==(outer.has(f)?1:2))||[...outer].some(f=>!F.has(f)))continue;
  const axis=T[0].filter(x=>T.every(t=>t.includes(x)));assert.equal(axis.length,2);
  caps.push({axis:k(axis),F});
}
assert.deepEqual(caps.map(({axis})=>axis).sort(),['0,1','2,3','4,5']);
const ports=[[0,2,4],[1,2,4],[0,3,4],[1,3,4],[0,2,5],[0,3,5],[1,2,5],[1,3,5]];
function signature({F},bits){
  const labels=ports.map((_,i)=>k(ports[i^((bits>>(i>>1))&1)]));
  const capNames=Array.from({length:4},()=>[]);
  for(const [i,f] of labels.entries())capNames[F.get(f)[0]].push(i);
  const names=capNames.map(k),es=[...F.values()].filter(x=>x.length===2)
    .map(([i,j])=>[names[i],names[j]].sort().join('|')).sort();
  return names.slice().sort().join(':')+';'+es.join(':');
}
for(let a=0;a<16;a++)for(let b=0;b<16;b++){
  const found=[];
  for(const A of caps)for(const B of caps)if(signature(A,a)===signature(B,b)){
    assert.equal(A.axis,B.axis);
    found.push(A.axis);
  }
  const xor=a^b, expected=[];
  if(!(xor&12))expected.push('0,1');
  if(!(xor&3))expected.push('2,3');
  if(!xor)expected.push('4,5');
  assert.deepEqual(found.sort(),expected);
}
console.log({minimalCaps:caps.length, pairwiseBoundaryAssignmentsChecked:256});
