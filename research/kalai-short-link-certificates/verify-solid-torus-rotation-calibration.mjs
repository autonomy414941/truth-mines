// Relative filling calibration only; this is not a counterexample.
import assert from 'node:assert/strict';

const K=x=>x.slice().sort((a,b)=>a-b).join(',');
const del=(x,i)=>x.filter((_,j)=>i!==j);
function props(T){
 const F=new Map(),E=new Map();for(const [i,t]of T.entries()){
  t.forEach((_,j)=>{let k=K(del(t,j));if(!F.has(k))F.set(k,[]);F.get(k).push(i);});
  for(let j=0;j<4;j++)for(let k=0;k<j;k++){let q=K([t[j],t[k]]);if(!E.has(q))E.set(q,[]);E.get(q).push(i);}
 }
 let L=T.map(()=>[]),B=T.map(()=>[]);for(const [k,v]of F){if(v.length===1)B[v[0]].push(k);else if(v.length===2){L[v[0]].push(v[1]);L[v[1]].push(v[0]);}else throw Error("nonmanifold ridge");}return {F,E,L,B};
}
function moves(T,P,max){
 const N=1+Math.max(...T.flat());
 const out=[],add=(Q,R,s,k)=>out.push({T:T.filter((_,i)=>!Q.includes(i)).concat(R.map(t=>t.slice().sort((a,b)=>a-b))),s,k});
 if(N<max)for(let i=0;i<T.length;i++)add([i],T[i].map((_,j)=>[...del(T[i],j),N]),"1-4",K(T[i]));
 for(const [k,q]of P.F)if(q.length===2){let f=k.split(',').map(Number),e=q.flatMap(i=>T[i].filter(x=>!f.includes(x)));if(!P.E.has(K(e)))add(q,f.map((_,j)=>[...del(f,j),...e]),"2-3",k);}
 for(const [k,q]of P.E)if(q.length===3){let e=k.split(',').map(Number),f=[...new Set(q.flatMap(i=>T[i]))].filter(x=>!e.includes(x)); if(f.length===3&&!P.F.has(K(f))&&[...P.F].every(([rid,inc])=>inc.length!==1||!e.every(x=>rid.split(',').map(Number).includes(x))))add(q,e.map(x=>[x,...f]),"3-2",k);}
 return out;
}
const seq=[["1-4","0,1,2,3"],["2-3","1,2,3"],["2-3","2,3,4"],["1-4","3,4,5,6"],["2-3","4,5,6"],["2-3","3,4,5"],["2-3","0,1,2"],["2-3","3,5,7"],["1-4","3,5,6,8"],["2-3","5,6,8"],["2-3","0,5,6"],["2-3","0,1,6"],["3-2","3,9"],["2-3","0,1,7"],["2-3","0,6,7"],["2-3","0,6,8"],["2-3","5,6,9"],["1-4","3,4,7,8"],["3-2","0,7"],["3-2","0,8"],["2-3","4,7,8"],["2-3","4,5,8"],["2-3","4,8,9"],["2-3","5,8,9"],["2-3","4,5,7"],["1-4","1,3,7,9"],["3-2","8,9"],["3-2","2,10"],["3-2","3,10"],["2-3","2,3,7"],["2-3","4,7,8"],["3-2","8,9"],["2-3","5,7,8"],["2-3","1,7,9"],["3-2","3,11"],["2-3","1,6,10"],["3-2","2,10"],["2-3","5,7,8"],["3-2","7,8"],["2-3","1,6,7"],["2-3","2,3,10"],["2-3","1,6,9"],["2-3","1,2,7"],["2-3","6,8,9"],["2-3","1,4,7"],["3-2","3,11"],["3-2","10,11"],["2-3","1,7,9"],["3-2","4,11"],["3-2","3,10"],["3-2","6,7"],["3-2","2,10"],["2-3","1,2,11"],["2-3","1,8,9"],["2-3","4,7,8"],["2-3","1,3,7"],["3-2","10,11"],["2-3","6,8,9"],["3-2","8,9"],["2-3","6,9,11"],["3-2","4,11"],["3-2","2,10"],["3-2","3,10"],["2-3","5,7,8"],["3-2","5,7"],["3-2","6,7"],["2-3","1,10,11"],["2-3","1,3,7"],["2-3","2,8,10"]];
let T=Array.from({length:7},(_,i)=>Array.from({length:4},(_,j)=>(i+j)%7).sort((a,b)=>a-b));
const boundary=P=>P.B.flat().sort();
const B=boundary(props(T));
for(const [kind,k] of seq){
 const choices=moves(T,props(T),256).filter(x=>x.s===kind&&x.k===k);
 assert.equal(choices.length,1);
 T=choices[0].T;
 assert.deepEqual(boundary(props(T)),B);
}
function portDistance(P){
 const ports=P.B.flatMap((b,i)=>b.map(k=>[k,i])).sort((a,b)=>a[0].localeCompare(b[0])),F=new Map(ports.map(([k],i)=>[k,i]));
 const p=ports.map(([k])=>F.get(K(k.split(',').map(x=>2*x%7)))), M=[];
 for(const [,i]of ports){
  let d=P.L.map(()=>-1),Q=[i]; d[i]=0;
  for(let a=0;a<Q.length;a++)for(const k of P.L[Q[a]])if(d[k]<0){d[k]=d[Q[a]]+1;Q.push(k);}
  assert.equal(Q.length,P.L.length); M.push(ports.map(([,j])=>d[j]));
 }
 let e=0;for(let i=0;i<p.length;i++)for(let j=0;j<i;j++)e+=Math.abs(M[i][j]-M[p[i]][p[j]]);
 return e;
}
const P=props(T),score=portDistance(P);
assert.equal(T.length,40);
assert.equal(score,12);
console.log(JSON.stringify({moves:seq.length,tetrahedra:T.length,noninvariantPortDistance:score}));
