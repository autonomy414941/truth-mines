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

if (process.argv.includes('--bounded-search')) {

function perm(a){return !a.length?[[]]:a.flatMap((v,i)=>perm(del(a,i)).map(p=>[v,...p]));}
function norm(T){
 const X=[...new Set(T.flat())].filter(x=>x>=7),P=perm(X);
 let best;for(let s=0;s<7;s++)for(let d of [1,6])for(const p of P){const q=T.map(t=>K(t.map(x=>x<7?(d*x+s)%7:7+p.indexOf(x)))).sort().join(';');if(!best||q<best)best=q;}
 return best;
}
const portOrder=boundary(props(T));
function read(P){
 let C=new Map();P.B.forEach((b,i)=>b.forEach(k=>C.set(k,i)));
 const M=[];
 for(const k of portOrder){
   const init=C.get(k),d=P.L.map(()=>-1),Q=[init];d[init]=0;
   for(let j=0;j<Q.length;j++)for(const w of P.L[Q[j]])if(d[w]<0){d[w]=d[Q[j]]+1;Q.push(w);}
   M.push(portOrder.map(k=>d[C.get(k)]));
 }return {P,M};
}
function rehead(k,m,s){return K(k.split(',').map(v=>(m*Number(v)+s)%7));}
function distances(Z,m,s){
 const p=portOrder.map(k=>portOrder.indexOf(rehead(k,m,s)));let out=[];
 for(let i=0;i<14;i++)for(let j=0;j<i;j++)out.push(Z.M[p[i]][p[j]]);
 return [Z.P.L.length,...out].join(',');
}
function iso(A,B,m,s){
 const l=A.P.L,r=B.P.L,n=l.length;assert.equal(n,r.length);
 const fixedA=A.P.B.map(b=>b.map(k=>rehead(k,m,s)).sort().join(':')),fixedB=B.P.B.map(b=>b.slice().sort().join(':'));
 let S=l.map((a,i)=>r.map((b,j)=>j).filter(j=>a.length===r[j].length&&fixedA[i]===fixedB[j])),I=Array(n).fill(-1),J=new Set();
 function go(){
   let i=-1,Q;for(let a=0;a<n;a++)if(I[a]<0){let p=S[a].filter(b=>!J.has(b)&&I.every((w,k)=>w<0||l[a].includes(k)===r[b].includes(w)));if(!p.length)return false;if(!Q||p.length<Q.length){i=a;Q=p;}}
   if(i<0)return I.slice();
   for(const j of Q){I[i]=j;J.add(j);let z=go();if(z)return z;J.delete(j);I[i]=-1;}return false;
 }return go();
}
T=Array.from({length:7},(_,i)=>Array.from({length:4},(_,j)=>(i+j)%7).sort((a,b)=>a-b));
const seen=new Set([norm(T)]),index=new Map(),raw=[];let S=[{T,seq:[]}],collisions=0, tested=0;
for(let level=0;level<=7;level++){
 let N=[];
 for(const o of S){
   const P=props(o.T),Z=read(P);assert.deepEqual(boundary(P),portOrder);const k=distances(Z,1,0);
   if(!index.has(k))index.set(k,[]);index.get(k).push({Z,o});raw.push({Z,o,level});
   if(level<7)for(const w of moves(o.T,P,10)){const key=norm(w.T);if(seen.has(key))continue;seen.add(key);N.push({T:w.T,seq:[...o.seq,[w.s,w.k]]});}
 }
 console.log(JSON.stringify({level,count:S.length}));
 S=N;
}
for(const {Z,o,level} of raw)for(const m of [2,5])for(let s=0;s<7;s++){
   tested++;const k=distances(Z,m,s);
   for(const q of index.get(k)??[]){collisions++;const M=iso(q.Z,Z,m,s);if(M){console.log({match:[o,q.o],M,m,s});process.exit(0);}}
}
console.log(JSON.stringify({charts:raw.length,tested,collisions,match:false}));
}

if (process.argv.includes('--tip-obstruction')) {
 const a = [1, 11], b = T.filter(t => a.every(x => t.includes(x)));
 const F = props(T).F;
 const cap = [[1, 2, 6], [1, 3, 4]].map(p => {
  const t = T.find(q => K(q) === K([...p, 11]));
  assert(t);
  const boundaryFaces = t.map((_, i) => K(del(t, i))).filter(k => F.get(k).length === 1);
  assert.deepEqual(boundaryFaces, [K(p)]);
  return t;
 });
 const edgeLink = b.map(t => t.filter(x => !a.includes(x)));
 const kept = b.filter(t => !cap.includes(t)).map(t => t.filter(x => !a.includes(x)));
 function linkGraph(edges) {
  const G = new Map();
  for (const [a, b] of edges) {
   if (!G.has(a)) G.set(a, []); if (!G.has(b)) G.set(b, []);
   G.get(a).push(b); G.get(b).push(a);
  }
  const unseen = new Set(G.keys()); let components = 0;
  while (unseen.size) {
   const Q = [unseen.values().next().value]; unseen.delete(Q[0]); components++;
   for (let i = 0; i < Q.length; i++) for (const v of G.get(Q[i])) if (unseen.delete(v)) Q.push(v);
  }
  return { components, degrees: [...G.values()].map(q => q.length) };
 }
 const before = linkGraph(edgeLink), after = linkGraph(kept);
 assert.equal(before.components, 1);
 assert(before.degrees.every(d => d === 2));
 assert.equal(after.components, 2);
 assert.equal(after.degrees.filter(d => d === 1).length, 4);
 console.log(JSON.stringify({edge:a, before:edgeLink, after:kept, components:after.components}));
}

export { T, props };
