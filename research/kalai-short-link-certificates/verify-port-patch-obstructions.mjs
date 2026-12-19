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
const size=m=>T.filter((_,i)=>m>>i&1).length,group=new Map(T.map((t,i)=>[K(t),i])),rep=m=>{
 const all=[];for(let s=0;s<7;s++)for(let d=1;d<=6;d++){
 let q=0;for(let i=0;i<14;i++)if(m>>i&1)q|=1<<group.get(K(T[i].map(v=>(d*v+s)%7)));
 all.push(q);}return Math.min(...all);
};
const count=new Map();for(const m of minimal){const z=size(m),a=count.get(z)??[0,new Set()];a[0]++;a[1].add(rep(m));count.set(z,a);}
assert.deepEqual([...count].map(([k,[n,r]])=>[k,n,r.size,[...r]]),[[8,7,1,[2367]],[9,42,1,[2557]]]);
const inc=(a,b)=>((b-a+10)%7)-3;
const windows=[];
for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)for(let c=b+1;c<7;c++)for(let d=c+1;d<7;d++){
 const q=[a,b,c,d];
 if(q.every((_,j)=>{
  const [u,v,w]=q.filter((_,i)=>i!==j);return inc(u,v)+inc(v,w)+inc(w,u)===0;
 }))windows.push(K(q));
}
assert.deepEqual(windows.sort(),Array.from({length:7},(_,i)=>K([0,1,2,3].map(j=>(i+j)%7))).sort());
console.log(JSON.stringify({byCount:[...data].sort((a,b)=>a[0]-b[0]),minimal:[...count].map(([k,[n,r]])=>[k,n,r.size,[...r]]),example:T.filter((_,i)=>minimal[0]>>i&1),bad:bad.length}));
