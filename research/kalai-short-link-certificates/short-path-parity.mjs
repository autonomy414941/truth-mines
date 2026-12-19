export function addShortPathParity({edgeMap, lambda, n, clauses:C, fresh}){
 const A=Array.from({length:n},()=>[]);
 for(const [k,x]of edgeMap){const [u,v]=k.split(',').map(Number),l=lambda.get(k);A[u].push({v,x,l});A[v].push({v:u,x,l});}
 const K=(xs)=>xs.slice().sort((a,b)=>a-b).join(',');
 const memo=new Map(),triggers=new Map(), Q=(a,b)=>{const k=K([a,b]);if(!memo.has(k))memo.set(k,fresh());return memo.get(k);};
 const two=(g,a,b,t)=>{C.push([...g,-a,-b,-t],[...g,-a,b,t],[...g,a,-b,t],[...g,a,b,-t]);};
 let paths=[0,0,0,0];
 for(let u=0;u<n;u++)for(const p of A[u]){
  if(u<p.v){const f=Q(u,p.v);C.push([-p.x,-p.l,f],[-p.x,p.l,-f]);paths[1]++;}
  for(const q of A[p.v])if(u<q.v){
   const k=K([u,q.v]),t=fresh();if(!triggers.has(k))triggers.set(k,[]);triggers.get(k).push(t);
   C.push([-p.x,-q.x,t],[-t,p.x],[-t,q.x]);
   two([-t],p.l,q.l,Q(u,q.v));paths[2]++;
  }
 }
 for(const [k,T]of triggers){
  const [u,v]=k.split(',').map(Number),a=Q(u,v),live=fresh();
  for(const t of T)C.push([-t,live]);C.push([-live,...T]);
  for(const [s,t]of [[u,v],[v,u]])for(const p of A[t])if(p.v!==s){two([-live,-p.x],a,p.l,Q(s,p.v));paths[3]++;}
 }
 return {classes:memo.size,triggers:triggers.size,paths};
}
