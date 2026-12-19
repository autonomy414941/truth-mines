import assert from 'node:assert/strict';
const key=t=>[...t].sort((a,b)=>a-b).join(',');
const C=(a,n)=>n===0?[[]]:a.flatMap((v,i)=>C(a.slice(i+1),n-1).map(t=>[v,...t]));
const O=[0,1].flatMap(a=>[2,3].flatMap(b=>[4,5].map(c=>[a,b,c])));
function flip(T,f){
  const two=T.filter(t=>f.every(x=>t.includes(x)));
  assert.equal(two.length,2);
  const uv=two.map(t=>t.find(x=>!f.includes(x)));
  assert(!T.some(t=>uv.every(x=>t.includes(x))));
  return T.filter(t=>!two.includes(t)).concat(C(f,2).map(e=>uv.concat(e)));
}
function ridges(T){
  const F=new Map();
  for(const [i,t]of T.entries())for(const x of C(t,3)){
    const f=key(x);(F.get(f)??F.set(f,[]).get(f)).push(i);
  }
  assert(F.values().every(on=>on.length===2));
  assert.equal(new Set(T.map(key)).size,T.length);
  return F;
}
const oct=O.map(t=>[7,...t]);
let outside=O.map(t=>[6,...t]);
for(const f of [[6,2,4],[6,0,5],[6,1,3]])outside=flip(outside,f);
const seed=oct.concat(outside);
const lastCenterBase=8;
const normal=oct.slice();
for(const [f,[i,j]]of ridges(seed)){
  if(i<8&&j<8)continue;
  const a=f.split(',').map(Number);
  if(i<8||j<8)normal.push([...a,lastCenterBase+Math.max(i,j)]);
  else for(const x of C(a,2))normal.push([...x,lastCenterBase+i,lastCenterBase+j]);
}
assert.equal(normal.length,70);
const F=ridges(normal), fixed=new Set(oct.map((_,i)=>i)), ports=new Set(O.flatMap(t=>C(t,2).map(key))), endpoints=new Set(),lengths=[];
for(const e of ports){
  const edge=e.split(',').map(Number), W=normal.flatMap((t,i)=>i>=8&&edge.every(v=>t.includes(v))?[i]:[]);
  const link=W.map(i=>normal[i].filter(v=>!edge.includes(v)));
  const M=new Map();
  for(const [a,b]of link){(M.get(a)??M.set(a,[]).get(a)).push(b);(M.get(b)??M.set(b,[]).get(b)).push(a);}
  const ends=[...M].filter(([,a])=>a.length===1).map(([v])=>v), path=[ends[0]];
  assert.deepEqual(ends.slice().sort(),O.filter(t=>edge.every(v=>t.includes(v))).map(t=>t.find(v=>!edge.includes(v))).sort());
  assert(M.values().every(a=>a.length<=2));
  for(const v of path){const w=M.get(v).find(w=>!path.includes(w));if(w!==undefined)path.push(w);}
  assert.equal(path.length,W.length+1);
  assert(W.length>=2);
  assert(path.slice(1,-1).every(x=>x>=8));
  for(const i of W)fixed.add(i);
  for(const v of edge.concat(path))endpoints.add(v);
  lengths.push(W.length);
}
assert.equal(endpoints.size,17);
const G=normal.map(()=>[]);
for(const [i,j]of F.values())if(!fixed.has(i)&&!fixed.has(j)){G[i].push(j);G[j].push(i);}
const free=normal.flatMap((_,i)=>fixed.has(i)?[]:[i]), q=[free[0]], seen=new Set(q);
for(const i of q)for(const j of G[i])if(!seen.has(j)){seen.add(j);q.push(j);}
assert.equal(q.length,free.length);assert.equal(q.length,33);
const accessible=new Set(q.flatMap(i=>normal[i]));
assert([...endpoints].every(v=>accessible.has(v)));
// A fully finite saturation for one two-tet exterior fan over cp=2,4.
const B=O.filter(t=>!(t.includes(2)&&t.includes(4))).concat([[0,2,6],[0,4,6],[1,2,6],[1,4,6]]);
let ext=B.map(t=>[8,...t]);
for(const e of [[2,5],[0,4],[1,3],[0,6],[1,4]])ext=flip(ext,[8,...e]);
const wedge=[[0,2,4,6],[1,2,4,6]];
const example=oct.concat(wedge,ext);
ridges(example);
assert.equal(example.length,25);
assert(!ext.some(t=>t.includes(2)&&t.includes(4)));
for(const e of [[0,1],[2,3],[4,5],[3,6],[5,6]])assert(ext.some(t=>e.every(x=>t.includes(x))));
console.log({seedTets:normal.length,freeTets:q.length,accessibleFanVertices:endpoints.size,fanLengths:lengths,finiteSingleFanTets:example.length});
export { normal, ports, fixed, endpoints };
