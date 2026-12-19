import { readFileSync } from 'node:fs';
import { K } from './verify-relative-cone-sat.mjs';
import { routing } from './verify-relative-port-routing.mjs';
const routingMode=process.argv.includes('--routing');

function adjOf(F,N){
 const A=Array.from({length:N},()=>[]);
 for(const [k,q]of F)if(q.length===2){const [a,b]=q.map(x=>Array.isArray(x)?x[0]:x);A[a].push(b);A[b].push(a);}
 return A;
}
function conn(A,skip=[]){const k=A.findIndex((_,i)=>!skip.includes(i));if(k<0)return true;const Q=[k],S=new Set(Q);for(let i=0;i<Q.length;i++)for(const j of A[Q[i]])if(!S.has(j)&&!skip.includes(j)){S.add(j);Q.push(j);}return Q.length===A.length-skip.length;}
function planarCubic(A,cap=150000){
 if(A.length<4||A.some(q=>q.length!==3))return false;
 for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)if(!conn(A,[i,j]))return false;
 const n=A.length,F=3*n/2-n+2,V=Array(3*n).fill(0),opp=A.flatMap((q,i)=>q.map(j=>3*j+A[j].indexOf(i))),R=opp.map(k=>3*Math.floor(k/3)+(k+1)%3);
 let num=0;
 function get(){if(++num>cap)return null;V.fill(0);let faces=0;for(let i=0;i<3*n;i++)if(!V[i]){faces++;let x=i;while(!V[x]){V[x]=1;x=R[x];}}return faces===F;}
 function go(i){if(i===n)return get();let z=go(i+1);if(z!==false)return z;
  for(let j=0;j<3;j++)R[opp[3*i+j]]=3*i+(j+2)%3;z=go(i+1);
  for(let j=0;j<3;j++)R[opp[3*i+j]]=3*i+(j+1)%3;return z;
 }
 return go(1);
}
function starCarriers(A,C,cap=80000){
 const N=A.length;let trials=0,abort=false,out=[],cubic=0,nonplanar=0,unknown=0;
 function go(S){
  if(++trials>cap){abort=true;return;}
  let changed=true;
  while(changed){
   changed=false;
   for(let i=0;i<N;i++)if(S[i]===1){
    const unseen=A[i].filter(j=>!S[j]),deg=A[i].filter(j=>S[j]===1).length;
    if(deg>3||deg+unseen.length<3)return;
    if(deg===3||deg+unseen.length===3)for(const j of unseen){S[j]=deg===3?-1:1;changed=true;}
   }
   for(let i=0;i<N;i++)if(S[i]!==1){
    const U=A[i].filter(j=>S[j]===1);
    const violation=U.length>=4||U.some(j=>U.some(k=>j!==k&&!A[j].includes(k)));
    if(violation){if(S[i]===-1)return;S[i]=1;changed=true;}
   }
  }
  let j=-1;
  for(let i=0;i<N&&j<0;i++)if(S[i]===1)for(const k of A[i])if(!S[k]){j=k;break;}
  if(j<0){
   const Q=S.flatMap((x,i)=>x===1?[i]:[]),M=new Map(Q.map((i,k)=>[i,k])),B=Q.map(i=>A[i].filter(j=>M.has(j)).map(j=>M.get(j)));
   cubic++;
   const p=peripheral(B);
   if(p.U)out.push({Q,p});else if(p.unknown)unknown++;else nonplanar++;
   return;
  }
  for(const k of [-1,1]){const Q=S.slice();Q[j]=k;go(Q);if(abort)return;}
 }
 const S=Array(N).fill(0);for(const i of C)S[i]=1;go(S);
 return {trials,abort,cubic,nonplanar,unknown,out};
}

function peripheral(A,cap=300000){
 const n=A.length;if(n<4||A.some(q=>q.length!==3))return {fail:true};
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(!conn(A,[i,j]))return {fail:true};
 let count=0,abort=false;const cycles=[];
 for(let s=0;s<n;s++){
  function dfs(p,S){
   if(++count>cap){abort=true;return;}
   const v=p.at(-1);
   for(const w of A[v])if(w>s&&!S.has(w)){
    const q=A[w].filter(u=>S.has(u));
    if(q.some(u=>u!==s&&u!==v))continue;
    if(p.length>=2&&q.includes(s)){
     if(p[1]<w&&conn(A,[...p,w]))cycles.push([...p,w]);
    }else if(q.length===1){S.add(w);dfs([...p,w],S);S.delete(w);}
    if(abort)return;
   }
  }
  dfs([s],new Set([s]));if(abort)return {unknown:true,count};
 }
 const E=new Map();
 for(let i=0;i<n;i++)for(const j of A[i])if(i<j)E.set(K([i,j]),0);
 for(const c of cycles)for(const [i,a]of c.entries()){const k=K([a,c[(i+1)%c.length]]);E.set(k,E.get(k)+1);}
 if([...E.values()].some(v=>v!==2)||n-E.size+cycles.length!==2)return {fail:true,count,cycles:cycles.length};
 const U=A.map(()=>[]);for(const [i,c]of cycles.entries())for(const j of c)U[j].push(i);
 if(U.some(x=>x.length!==3)||new Set(U.map(K)).size!==n)return {fail:true,count,cycles:cycles.length};
 return {count,cycles,U};
}
function recoverBoundaryMarks(U,Q,P){
 const labs=new Map(),links=new Map();for(const i of Q)if(P.has(i)){
  const s=P.get(i),j=Q.indexOf(i);
  for(const u of s)if(!labs.has(u))labs.set(u,[]);for(const u of s)labs.get(u).push(i);
  for(const v of U[j])if(!links.has(v))links.set(v,[]);for(const v of U[j])links.get(v).push(i);
 }
 const group=M=>{const G=new Map();for(const [v,L]of M){const k=K(L);if(!G.has(k))G.set(k,[]);G.get(k).push(v);}return G;};
 const B=group(labs),A=group(links);
 if(B.size!==A.size||[...B].some(([k,q])=>q.length!==A.get(k)?.length))return null;
 const fixed=new Map();let ways=1;for(const [k,u]of A){const b=B.get(k);if(u.length===1)fixed.set(u[0],b[0]);else for(let i=2;i<=u.length;i++)ways*=i;}
 return {fixed,ways};
}

const N=58,core=(b,i)=>1+7*b+(i-1),hub=(b,r,h,p)=>22+((2*b+r)*2+h)*3+p;
const board=[], C=[0,core(0,1),core(1,1),core(2,1)],labels=[[1,2,4],[2,4,5],[1,3,4],[1,2,6]],P=new Map(C.map((i,j)=>[i,labels[j]]));
for(let b=0;b<3;b++){
 for(let i=1;i<8;i++)for(const q of [1,2,4])if(i<(i^q))board.push([core(b,i),core(b,i^q)]);
 board.push([0,core(b,1)]);
 for(let r=0;r<2;r++){
  for(let h=0;h<2;h++){
   for(let p=0;p<3;p++)board.push([hub(b,r,h,p),hub(b,r,h,(p+1)%3)]);
   board.push([hub(b,r,h,0),core(b,(h^r)?4:2)]);
  }
  board.push([hub(b,r,0,1),hub(b,r,1,1)]);
  for(let s=0;s<2;s++)board.push([hub(b,r,1,2),hub((b+1)%3,s,0,2)]);
 }
}
const A=Array.from({length:N},()=>[]);
for(const [a,b]of board){A[a].push(b);A[b].push(a);}
const rot=[0,...Array.from({length:21},(_,i)=>core((Math.floor(i/7)+1)%3,(i%7)+1)),...Array.from({length:36},(_,i)=>hub((Math.floor(i/12)+1)%3,Math.floor(i/6)%2,Math.floor(i/3)%2,i%3))];
if(rot.some((j,i)=>rot[rot[j]]!==i||K(A[i].map(a=>rot[a]))!==K(A[j])))throw Error('not an automorphism');
if(A.some(q=>q.length>4||new Set(q).size!==q.length))throw Error('degree');
function frame(bits){
 const Q=[...Array.from({length:22},(_,i)=>i),...bits.flatMap((r,b)=>[0,1].flatMap(h=>[0,1,2].map(p=>hub(b,r,h,p))))],M=new Map(Q.map((x,i)=>[x,i])), L=Q.map(i=>A[i].filter(j=>M.has(j)).map(j=>M.get(j)));
 if(A.some((q,i)=>!M.has(i)&&q.filter(j=>M.has(j)).some(j=>q.some(k=>M.has(k)&&j!==k&&!A[j].includes(k)))))throw Error('exterior clique');
 const p=peripheral(L);if(!p.U)throw Error(JSON.stringify(p));
 const m=recoverBoundaryMarks(p.U,Q,P);if(!m||m.ways!==1)throw Error('marks');
 const exits=new Map();
 for(const i of C)for(const j of A[i])if(M.has(j)&&!C.includes(j)){
  const e=p.U[M.get(i)].filter(v=>p.U[M.get(j)].includes(v)).map(v=>m.fixed.get(v));
  exits.set(K([i,j]),e);
 }
 return {Q,exits,peripheral:p.cycles.length};
}
const S=frame([0,0,1]),T=frame([1,0,0]),R=frame([0,0,0]),tests=[];
for(const H of [S,T,R]){
 let bad=0;
 for(const [k,e]of H.exits){
  const j=K(k.split(',').map(x=>rot[Number(x)])),w=H.exits.get(j);
  if(!w||K(e.map(x=>2*x%7))!==K(w))bad++;
 }
 tests.push({Q:H.Q.length,peripheral:H.peripheral,failures:bad,exits:[...H.exits].map(([k,e])=>[k,K(e)])});
}
if(K(S.Q.map(j=>rot[j]))!==K(T.Q)||tests[0].failures===0||tests[2].failures!==0)throw Error('unexpected equivariance');
if(!routingMode)console.log(JSON.stringify({nodes:N,tests}));

const E=board.map(q=>q.slice()),rotate=rot.slice(),port=new Map(P),bufferOrbits=[],S0=new Set(A.flatMap((q,i)=>q.length===3&&!P.has(i)?[i]:[]));
let num=N;
function newOrbit(){const x=[num,num+1,num+2];num+=3;x.forEach((v,i)=>rotate[v]=x[(i+1)%3]);return x;}
while(S0.size){
 const t=S0.values().next().value,Q=[t,rot[t],rot[rot[t]]];
 if(new Set(Q).size!==3||Q.some(v=>!S0.has(v)))throw Error('bad core orbit');
 Q.forEach(v=>S0.delete(v));
 const B=newOrbit();bufferOrbits.push(B);
 B.forEach((v,i)=>E.push([v,Q[i]],[v,B[(i+1)%3]]));
}
if(bufferOrbits.length!==12)throw Error('wrong orbit count');
const BT=[];for(let i=0;i<7;i++)for(const j of [1,2])BT.push([i,(i+j)%7,(i+3)%7].sort((a,b)=>a-b));
const left=new Map(BT.map(q=>[K(q),q]));for(const q of P.values())left.delete(K(q));
const t=num++;rotate[t]=t;port.set(t,[3,5,6]);left.delete("3,5,6");
for(const v of bufferOrbits[9])E.push([t,v]);
for(let j=0;j<3;j++){
 const B=newOrbit(),Q=[left.values().next().value];
 for(let k=1;k<3;k++)Q.push(Q[k-1].map(x=>2*x%7).sort((a,b)=>a-b));
 Q.forEach((q,i)=>{port.set(B[i],q);left.delete(K(q));for(let k=0;k<3;k++)E.push([B[i],bufferOrbits[3*j+k][i]]);});
}
for(let j=0;j<3;j++)E.push([bufferOrbits[10][j],bufferOrbits[11][j]]);
const G=Array.from({length:num},()=>[]);
for(const [u,v]of E){G[u].push(v);G[v].push(u);}
if(left.size||port.size!==14||G.some((q,i)=>q.length!==(port.has(i)?3:4)||new Set(q).size!==q.length||K(q.map(j=>rotate[j]))!==K(G[rotate[i]]))||[...port].some(([i,p])=>K(p.map(x=>2*x%7))!==K(port.get(rotate[i]))))throw Error('completion');
const slots=G.map((q,i)=>Array.from({length:4},(_,j)=>j).slice(port.has(i)?1:0)),F=new Map(E.map(([a,b],i)=>['x'+i,[[a,slots[a].shift()],[b,slots[b].shift()]]]));
for(const [i,p]of port)F.set(K(p),[[i,0]]);
if(!routingMode)console.log(JSON.stringify({total:num,ports:port.size,edges:E.length}));

if(routingMode){
 const out=routing(F,num,1);
 console.log("p cnf "+out.vars+" "+out.cs.length);
 for(const q of out.cs)console.log(q.join(' ')+' 0');
}


function exteriorLinks(A,Q,U){
 const idx=new Map(Q.map((a,i)=>[a,i])), out=A.flatMap((_,i)=>idx.has(i)?[]:[i]), forced=new Map(), violations=[];
 for(const i of out){
  const S=new Set(A[i].filter(j=>idx.has(j)).flatMap(j=>U[idx.get(j)]));
  forced.set(i,S);if(S.size>4)violations.push(["overfull-corner-set",i,[...S]]);
  for(const [j,t]of idx)if(!A[i].includes(j)&&U[t].every(x=>S.has(x)))violations.push(["forced-carrier-adjacency",i,j]);
 }
 for(const [h,i]of out.entries())for(const j of out.slice(0,h)){
  const A0=forced.get(i),B0=forced.get(j);
  if(A[i].includes(j)){
   if(new Set([...A0,...B0]).size>5)violations.push(["adjacent-union",i,j,[...A0],[...B0]]);
  }else if([...A0].filter(v=>B0.has(v)).length>2)violations.push(["nonadjacent-intersection",i,j,[...A0],[...B0]]);
 }
 return violations;
}

const collisionCounts=[];
for(let mask=0;mask<8;mask++){
 const H=frame([0,1,2].map(i=>mask>>i&1)),M=new Map(H.Q.map((q,i)=>[q,i]));
 const p=peripheral(H.Q.map(i=>A[i].filter(j=>M.has(j)).map(j=>M.get(j))));
 const n=exteriorLinks(A,H.Q,p.U).filter(q=>q[0]==="adjacent-union").length;
 if(n<6)throw Error("missing expected rim collision");
 collisionCounts.push(n);
}
if(!routingMode)console.log(JSON.stringify({adjacentUnionViolations:collisionCounts}));
if(process.argv.includes("--phantom")){
 const path=process.argv[process.argv.indexOf("--phantom")+1],D=JSON.parse(readFileSync(path,"utf8")),FF=new Map();
 for(const [i,t]of D.out.entries())for(let j=0;j<4;j++){
  const k=K(t.filter((_,h)=>h!==j));if(!FF.has(k))FF.set(k,[]);FF.get(k).push(i);
 }
 const GG=adjOf(FF,D.out.length);
 for(const Q of [D.S??D.P,D.real]){
  const M=new Map(Q.map((q,i)=>[q,i])),p=peripheral(Q.map(i=>GG[i].filter(j=>M.has(j)).map(j=>M.get(j))),2000000);
  if(!p.U)throw Error("carrier not recovered");
  const v=exteriorLinks(GG,Q,p.U);
  if(v.length)throw Error("unexpected exterior violation");
  console.log(JSON.stringify({tetrahedra:D.out.length,carrier:Q.length,exteriorViolations:v.length}));
 }
}
