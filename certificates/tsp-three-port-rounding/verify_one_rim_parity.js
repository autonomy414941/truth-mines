"use strict";
function check(ok,msg){if(!ok)throw Error(msg);}
if(process.argv.includes("--negative")){
 check(2*(6-1)+2*0<=8,"wrong half-odd local budget");
}
const E=[];
for(let i=0;i<5;i++)E.push([i,(i+1)%5],[i,i+5],[i+5,5+(i+2)%5]);
const N=Array.from({length:10},(_,i)=>E.flatMap(([u,v])=>u===i?[v]:v===i?[u]:[]));
const ports=N[0],F=E.filter(([a,b])=>a&&b);
const cls=([a,b])=>ports.includes(a)||ports.includes(b)?0:1;
function vector(path,extra,cycle=false){
 const n=9, d=Array(10).fill(0), adj=Array.from({length:10},()=>[]);
 const odd=path.slice(cycle?0:1).map((x,i)=>cycle?[x,path[(i+1)%path.length]]:[x,path[i]]);
 for(const [l,m] of [[odd,1],[extra,2]])for(const [u,v] of l){check(N[u].includes(v),"nonedge");d[u]+=m;d[v]+=m;adj[u].push(v);adj[v].push(u);}
 const V=[1], seen=new Set(V);for(const u of V)for(const v of adj[u])if(!seen.has(v)){seen.add(v);V.push(v);}
 check(V.length===n,"disconnected fragment");
 check(d.slice(1).every((x,i)=>(x&1)===Number(!cycle&&[path[0],path.at(-1)].includes(i+1))),"wrong odd endpoints");
 const sums=[0,0], os=[0,0];for(const e of odd){sums[cls(e)]++;os[cls(e)]++}
 for(const e of extra)sums[cls(e)]+=2;
 return [os,sums];
}
const A=vector([1,2,3,8,5],[[6,8],[2,7],[7,9],[3,4]]);
const B=vector([1,2,7,9,6,8,5],[[3,4],[4,9]]);
const C=vector([1,2,3,4,9,7,5,8,6],[],true);
check(A[0].join()==="2,2"&&B[0].join()==="2,4"&&C[0].join()==="6,3","incorrect path counts");
check(A[1].join()==="4,8"&&B[1].join()==="6,4","incorrect attachment counts");
const labels=Array.from({length:12},(_,i)=>i); // check fair arcs on all even nonempty mark sets
for(let mask=0;mask<4096;mask++){
 const marks=labels.filter(i=>mask>>i&1);if(!marks.length||marks.length%2)continue;
 const phases=[Array(12).fill(0),Array(12).fill(0)];
 for(let j=0;j<marks.length;j++){const end=marks[(j+1)%marks.length]+(j+1===marks.length?12:0);
  for(let e=marks[j];e<end;e++){phases[0][e%12]=1+(j&1);phases[1][e%12]=2-(j&1);}
 }
 for(let j=0;j<12;j++){
  check(phases[0][j]+phases[1][j]===3,"incorrect fair cap");
  for(const p of phases)check((p[j]+p[(j+11)%12])%2===Number(Boolean(mask>>j&1)),"incorrect marked parity");
 }
}
console.log("PASS one-rim parity and optimal fragment witnesses");
