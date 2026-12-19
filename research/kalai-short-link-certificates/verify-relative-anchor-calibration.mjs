import assert from 'node:assert/strict';
import {T,props} from './verify-solid-torus-rotation-calibration.mjs';
function check(T){
 const K=(a,b)=>[a,b].sort((x,y)=>x-y).join(','),E=new Map(),B=[],P=props(T);
 const edge=(a,b)=>{if(a===b)return 0n;const k=K(a,b);if(!E.has(k))E.set(k,E.size);return 2n<<BigInt(E.get(k));};
 function insert(x){while(x>1n){const j=x.toString(2).length-1;if(B[j])x^=B[j];else{B[j]=x;return;}}assert.equal(x,0n);}
 for(const [f]of P.F){const [a,b,c]=f.split(',').map(Number);insert(edge(a,b)^edge(a,c)^edge(b,c));}
 function cbit(a,b){return (((b-a+10)%7-3-(b-a))/7)&1;}
 for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)insert(edge(a,b)^BigInt(cbit(a,b)));
 let x=1n;const parity=v=>(v.toString(2).split('1').length-1)&1;
 for(let i=1;i<B.length;i++)if(B[i]&&parity(B[i]&x))x^=1n<<BigInt(i);
 assert(B.filter(Boolean).every(q=>!parity(q&x)));
 const primal=(a,b)=>parity(edge(a,b)&x);
 const p=T.map(t=>new Map(t.map(v=>[v,primal(t[0],v)])));
 for(const t of T){const i=T.indexOf(t),A=t.filter(v=>v<7);for(const a of A)for(const b of A)assert.equal(p[i].get(a)^p[i].get(b),cbit(a,b));}
 let ones=0;
 for(const [f,uv]of P.F)if(uv.length===2){
  const [u,v]=uv, t=f.split(',').map(Number);
  const z=t.map(a=>p[u].get(a)^p[v].get(a));
  assert(z.every(a=>a===z[0]));ones+=z[0];
 }
 const N=T.map(()=>[]),L=new Map();
 for(const [f,uv]of P.F)if(uv.length===2){
  const [u,v]=uv;N[u].push(v);N[v].push(u);const a=Number(f.split(',')[0]);L.set(K(u,v),p[u].get(a)^p[v].get(a));
 }
 const cycles=[];
 for(let r=0;r<T.length;r++)(function go(D,w){
  const u=D.at(-1);
  if(D.length>=3&&N[u].includes(r)){
   if(D[1]<u&&(w^L.get(K(u,r))))cycles.push(D);
   return;
  }
  if(D.length===8)return;for(const v of N[u])if(v>r&&!D.includes(v)&&!D.slice(1,-1).some(x=>N[x].includes(v)))go([...D,v],w^L.get(K(u,v)));
 })([r],0);
 const min=Math.min(...cycles.map(c=>c.length)),small=cycles.filter(c=>c.length===min);
 if(T.length===7)assert.deepEqual(small,[[0,1,2,3,4,5,6]]);
 else assert.deepEqual(small,[[12,22,17,29,30,20,28,26]]);
 console.log(JSON.stringify({tetrahedra:T.length,min,cycles:small}));
}
check(Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7]));check(T);
