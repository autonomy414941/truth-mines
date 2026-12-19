import assert from 'node:assert/strict';

const T=[];for(let i=0;i<7;i++)for(const j of [1,2])T.push([i,(i+j)%7,(i+3)%7].sort((a,b)=>a-b));
const K=q=>[...q].sort((a,b)=>a-b).join(','), M=new Map();
for(const [i,t]of T.entries())for(let j=0;j<3;j++){const k=K(t.filter((_,h)=>h!==j));if(!M.has(k))M.set(k,[]);M.get(k).push(i);}
const a=T.map(()=>[]);for(const [k,[i,j]]of M){a[i].push([j,k]);a[j].push([i,k]);}
function comps(V,next){const S=new Set(V),A=[];while(S.size){
 const Q=[S.values().next().value];S.delete(Q[0]);for(let i=0;i<Q.length;i++)for(const j of next(Q[i]))if(S.delete(j))Q.push(j);
 A.push(Q);
}return A;}
const bad=[],data=new Map();for(let mask=1;mask<(1<<14);mask++){
 const U=T.flatMap((_,i)=>mask>>i&1?[i]:[]),S=new Set(U);
 if(comps(U,i=>a[i].map(u=>u[0])).length!==1)continue;
 const r=new Map();let V=0;
 for(let v=0;v<7;v++){const Q=U.filter(i=>T[i].includes(v));for(const C of comps(Q,i=>a[i].filter(([,k])=>k.split(',').map(Number).includes(v)).map(x=>x[0]))){
 for(const i of C)r.set(v+','+i,V);V++;
 }}
 let E=0;const B=new Map();
 for(const [k,p]of M){
  const q=p.filter(i=>S.has(i));if(!q.length)continue;E++;
  if(q.length===1){const [i,j]=k.split(',').map(v=>r.get(v+','+q[0]));if(!B.has(i))B.set(i,[]);if(!B.has(j))B.set(j,[]);B.get(i).push(j);B.get(j).push(i);}
 }
 if([...B.values()].some(p=>p.length!==2))throw Error('not a normalized surface');
 const b=comps(B.keys(),i=>B.get(i)).length,chi=V-E+U.length,g=(2-b-chi)/2;
 if(!Number.isInteger(g)||g<0||g>1)throw Error('unexpected genus');
 const c=data.get(U.length)??[0,0];c[g]++;data.set(U.length,c);
 if(g>0)bad.push(mask);
}
const minimal=bad.filter(m=>!bad.some(x=>x!==m&&(x&m)===x));

const edges=[...M.values()].map(K),m=new Map(T.map((t,i)=>[K(t),i])),rot=T.map(t=>m.get(K(t.map(v=>2*v%7))));
const edgeRep=e=>{let q=e.split(',').map(Number),O=[];for(let i=0;i<3;i++){O.push(K(q));q=q.map(v=>rot[v]);}return O.sort()[0];};
const orbit=[...new Set(edges.map(edgeRep))],count=new Map(), examples=new Map(),badSet=new Set(bad),goodH=[];
for(let q=0;q<(1<<orbit.length);q++){
 const E=edges.filter(e=>q>>orbit.indexOf(edgeRep(e))&1),R=T.map(()=>[]);
 for(const e of E){const [a,b]=e.split(',').map(Number);R[a].push(b);R[b].push(a);}
 const part=comps(T.map((_,i)=>i),i=>R[i]);
 if(part.some(Q=>badSet.has(Q.reduce((m,i)=>m|(1<<i),0))))continue;
 if(part.some(Q=>Q.some(i=>a[i].some(([j])=>Q.includes(j)&&!R[i].includes(j)))))continue;
 const k=part.length;if(!count.has(k))count.set(k,0);
 count.set(k,1+count.get(k));examples.set(k,[...part.map(t=>t.length)].sort((a,b)=>b-a));
 goodH.push([q,k,E.length,part.map(p=>p.length)]);
}
assert.equal(orbit.length,7);assert.equal(goodH.length,65);assert.equal(Math.max(...goodH.map(g=>g[2])),12);
console.log(JSON.stringify({orbits:orbit.length,allowed:goodH.length,counts:[...count].sort((a,b)=>a[0]-b[0]),examples:[...examples],maxEdges:Math.max(...goodH.map(g=>g[2]))}));
