import assert from 'node:assert/strict';
const K=t=>t.slice().sort((a,b)=>a-b).join(',');
const C=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>C(a.slice(i+1),n-1).map(t=>[x,...t]));
const bit=i=>1n<<BigInt(i), hi=x=>x.toString(2).length;
const parent=[[0,2,3],[0,1,3],[0,1,2]],a=[0,3,4],b=[0,2,4],c=[1,5,6];
const F=[[parent[0],a,b],[parent[1],a,c],[parent[2],b,c]];
// All equal labels follow the actual declared face gluings.
for(const v of new Set(F.flat(2))){
 const n=F.filter(f=>f.some(t=>t.includes(v))).length;
 assert([a,b,c].filter(f=>f.includes(v)).length>=n-1);
}
assert.equal(new Set(parent.concat([a,b,c]).map(K)).size,6);
const E=F.map(T=>[...new Map(T.flatMap(t=>C(t,2)).map(e=>[K(e),e])).values()]);
const small=E.map((e,i)=>i===1?e.concat([[0,5]]):e);
function cycles(E){
 const M=new Map(),Z=[];
 for(const [i,[a,b]]of E.entries()){
  let v=bit(a)|bit(b),z=bit(i);
  while(v&&M.has(hi(v))){const [w,c]=M.get(hi(v));v^=w;z^=c;}
  if(v)M.set(hi(v),[v,z]);else Z.push(z);
 }
 return Z;
}
function total(E){
 const V=[...new Set(E.flat().map(K))];
 const z=E.flatMap(Q=>cycles(Q).map(z=>Q.reduce((s,e,i)=>z&bit(i)?s|bit(V.indexOf(K(e))):s,0n)));
 const M=new Map();
 for(let x of z){while(x&&M.has(hi(x)))x^=M.get(hi(x));if(x)M.set(hi(x),x);}
 return {kernel:z.length-M.size,cycles:E.map(e=>cycles(e).length),parentEdges:V.filter(e=>e.split(',').map(Number).every(v=>v<4)).length};
}
assert.deepEqual(total(E),{kernel:3,cycles:[3,3,3],parentEdges:6});
assert.deepEqual(total(small),{kernel:3,cycles:[3,4,3],parentEdges:6});
console.log({abstractPrivateChord:'0,5',before:total(E),after:total(small)});
