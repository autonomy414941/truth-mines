import { pathToFileURL } from 'node:url';
import { K, graph, moves, init, synth } from './verify-relative-cone-sat.mjs';
function routing(F,N,mode=1){
 let vars=0;const cs=[],fresh=()=>++vars,ub=(vs,k,gate=[])=>{
  if(k<0){cs.push(gate);return;}
  if(k===0){for(const v of vs)cs.push([...gate,-v]);return;}
  if(k>=vs.length)return;
  let R=[];
  for(const v of vs){let S=Array.from({length:k},fresh);
   cs.push([...gate,-v,S[0]]);
   R.forEach((x,i)=>{cs.push([...gate,-x,S[i]]);cs.push(i===k-1?[...gate,-x,-v]:[...gate,-x,-v,S[i+1]]);});R=S;
  }
 };
 const y=Array.from({length:N},()=>Array.from({length:7},fresh)),A=Array.from({length:N},()=>[]),B=Array.from({length:N},()=>[]),boundary=new Map();
 for(const [k,q]of F){
  if(q.length===2){const [[a],[b]]=q;A[a].push(b);A[b].push(a);}
  else{const a=q[0][0],p=k.split(',').map(Number);boundary.set(k,a);B[a].push(p);for(const u of p)cs.push([y[a][u]]);}
 }
 const inc=(a,b)=>((b-a+10)%7)-3,edges=[],tris=[];
 for(let i=0;i<7;i++)for(let j=0;j<i;j++){edges.push([j,i]);for(let k=0;k<j;k++)tris.push([k,j,i]);}
 for(let i=0;i<N;i++){
  ub(y[i],mode?4:3);
  for(const t of tris){
   const k=K(t),bv=boundary.get(k);
   if(bv!==undefined){if(bv!==i)cs.push(t.map(v=>-y[i][v]));}
   else if(!mode||inc(t[0],t[1])+inc(t[1],t[2])+inc(t[2],t[0])!==0)cs.push(t.map(v=>-y[i][v]));
  }
 }
 for(let i=0;i<N;i++)for(let j=0;j<i;j++){
  const meet=y[i].map((x,k)=>{const l=fresh(),z=y[j][k];cs.push([-l,x],[-l,z],[l,-x,-z]);return l;});
  ub(meet,A[i].includes(j)?3:2);
 }
 for(let v=0;v<7;v++){
  const Y=y.map(q=>q[v]);ub(Y.map(x=>-x),N-4);
  let c=fresh();cs.push([-c]);
  for(const w of Y){const d=fresh();cs.push([c,w,-d],[c,-w,d],[-c,w,d],[-c,-w,-d]);c=d;}
  cs.push([-c]);
  for(let i=0;i<N;i++){
   const d=3-B[i].filter(t=>t.includes(v)).length, q=A[i].map(j=>y[j][v]);
   ub(q,d,[-y[i][v]]);ub(q.map(w=>-w),q.length-d,[-y[i][v]]);
  }
 }
 for(const e of edges){
  const x=y.map(p=>{const l=fresh(),a=p[e[0]],b=p[e[1]];cs.push([-l,a],[-l,b],[l,-a,-b]);return l;});
  for(let i=0;i<N;i++){
   const d=2-B[i].filter(t=>e.every(v=>t.includes(v))).length, q=A[i].map(j=>x[j]);
   ub(q,d,[-x[i]]);ub(q.map(v=>-v),q.length-d,[-x[i]]);
  }
 }
 if(mode)for(const t of tris)if(!boundary.has(K(t))&&inc(t[0],t[1])+inc(t[1],t[2])+inc(t[2],t[0])===0){
  const x=y.map(p=>{const l=fresh(),a=t.map(v=>p[v]);for(const u of a)cs.push([-l,u]);cs.push([l,...a.map(v=>-v)]);return l;});
  for(let i=0;i<N;i++){const q=A[i].map(j=>x[j]);cs.push([-x[i],...q]);ub(q,1,[-x[i]]);}
 }
 return {vars,cs};
}
export { routing };

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
const args=process.argv.slice(2), p=Number(args[0]),mode=args.includes("--no-interior-boundary-triples")?0:1;
let T,F;
if(p<0){T=Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7].sort((a,b)=>a-b));F=graph(T).F;}
else{
 const Q=moves(init,1).flatMap(s=>moves(s,2)).flatMap(s=>moves(s,2));
 const S=Q[0];T=S.T;F=args.includes("--seed")?graph(T).F:synth(S)[p].Y;
}
const C=routing(F,T.length,mode);
console.log("p cnf "+C.vars+" "+C.cs.length);
for(const q of C.cs)console.log(q.join(' ')+' 0');
}
