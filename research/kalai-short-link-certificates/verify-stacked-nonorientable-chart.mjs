import assert from 'node:assert/strict';
const T=[[0,2,3,4],[3,0,1,23],[3,0,23,4],[3,23,1,6],[3,23,6,24],[6,3,1,24],[3,23,24,5],[3,23,5,4],[5,3,24,4],[1,6,24,25],[1,6,25,5],[1,25,24,4],[1,25,4,5],[4,1,24,5],[0,2,1,29],[0,2,29,6],[0,2,6,4],[6,0,29,4],[5,1,6,30],[5,30,1,0],[5,30,0,29],[0,5,1,29],[30,5,6,31],[30,5,31,29],[30,31,6,4],[30,31,4,29],[4,30,6,29],[0,32,2,3],[0,32,1,3],[0,32,1,2]];
const K=a=>[...a].sort((a,b)=>a-b).join(',');
const C=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>C(a.slice(i+1),n-1).map(t=>[x,...t]));
const S=(t,n)=>[...new Map(t.flatMap(x=>C(x,n)).map(x=>[K(x),x])).values()];
const bit=i=>1n<<BigInt(i);
function rank(A){const M=new Map();for(let b of A)while(b){const h=b.toString(2).length;
  if(!M.has(h)){M.set(h,b);break;}b^=M.get(h);}return M.size;}
function incidence(cols,rows,d){const names=rows.map(K);return cols.map(c=>C(c,d).reduce((s,e)=>s|bit(names.indexOf(K(e))),0n));}
function betti2(t){
  const F=S(t,3),E=S(t,2);
  return F.length-rank(incidence(F,E,2))-rank(incidence(t,F,3));
}
function relativeRank(t,p){
  const F=S(t,3).filter(f=>t.filter(Q=>f.every(v=>Q.includes(v))).length===2),E=S(t,2);
  const V=new Set(p.flat());
  const mask=E.reduce((s,e,i)=>e.every(v=>V.has(v))?s:s|bit(i),0n);
  const I=incidence(F,E,2);
  return rank(I)-rank(I.map(x=>x&mask));
}
const A=T.slice(1,14), B=T.slice(14,27), P=T.slice(0,27);
for(const t of [A,B,P,T])assert.equal(betti2(t),0);
assert.deepEqual([relativeRank(A,[[0,1,3],[0,3,4],[1,5,6]]),
  relativeRank(B,[[0,1,2],[0,2,4],[1,5,6]]),
  relativeRank(P,[[0,1,2],[0,2,3],[0,1,3]])],[4,4,0]);
assert(!T[0].some(v=>T.every(t=>t.includes(v))));
const N=new Map(T.map((_,i)=>[i,new Set()]));
for(let i=0;i<T.length;i++)for(let j=0;j<i;j++)if(T[i].filter(x=>T[j].includes(x)).length===3){N.get(i).add(j);N.get(j).add(i);}
assert(N.size===30&&[...N.values()].every(e=>e.size===3));
const seq=[[3,4,5],[6,7,8],[11,12,13],[9,10,32],[15,16,17],[19,20,21],[24,25,26],[22,23,36],[18,35,37],[14,34,38],[27,28,29],[0,39,40],[1,2,41]];
for(const [i,q] of seq.entries()){
  assert(q.every(x=>q.every(y=>x===y||N.get(x).has(y))));
  const d=q.map(v=>[...N.get(v)].find(w=>!q.includes(w)));
  assert.equal(new Set(d).size,3);
  const v=30+i;
  q.forEach((x,j)=>{N.delete(x);N.get(d[j]).delete(x);N.get(d[j]).add(v);});
  N.set(v,new Set(d));
}
assert(N.size===4&&[...N.values()].every(e=>e.size===3));
for(const H of [[4,5,9,11,13,8,6],[14,15,17,26,25,23,20,21]]){
 const pi=H.reduce((s,i,pos)=>{const j=H[(pos+1)%H.length],I=T[i].slice().sort((a,b)=>a-b),J=T[j].slice().sort((a,b)=>a-b);
 assert.equal(I.filter(v=>J.includes(v)).length,3);
 const p=I.findIndex(v=>!J.includes(v)),q=J.findIndex(v=>!I.includes(v));
 return s^(1^((p+q)&1));},0);
 assert.equal(pi,1);
}
console.log('30 tetrahedra: stacked dual, no common apex, H2=0, two explicit odd orientation holonomies');
