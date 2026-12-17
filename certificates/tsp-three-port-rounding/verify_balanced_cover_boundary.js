"use strict";
function check(x,m){if(!x)throw Error(m);}
const E=[];
for(let i=0;i<5;i++)E.push([i,(i+1)%5],[i,i+5],[i+5,5+(i+2)%5]);
const G=Array.from({length:10},(_,i)=>E.flatMap(([a,b])=>a===i?[b]:b===i?[a]:[]));
const ports=G[0], all=[...Array(10).keys()];
let ham=0;
function paths(start,forbid,visit){
 function dfs(v,path,seen){visit(v,path);for(const w of G[v])if(w!==forbid&&!(seen>>w&1))dfs(w,[...path,w],seen|(1<<w));}
 dfs(start,[start],1<<start);
}
paths(0,-1,(v,p)=>{if(p.length===10&&G[v].includes(0))ham++;});
check(ham===0,"Petersen has Hamilton circuit");
for(const a of ports)for(const b of ports)if(a<b){
 const omissions=new Set();
 paths(a,0,(v,p)=>{if(v!==b)return;check(p.length<=8,"too long a port path");if(p.length===8)for(const w of all)if(w&&!p.includes(w))omissions.add(w);});
 check(omissions.has(ports.find(x=>x!==a&&x!==b)),"no omitted-port witness");
 check([...omissions].some(x=>!ports.includes(x)),"no omitted-interior witness");
}
const H=[];
const B=Array.from({length:6},(_,i)=>Array.from({length:3},(_,j)=>j+(i<3?3:0)));
for(let i=0;i<5;i++)for(const [a,b] of E)if(a&&b)H.push([9*i+a-1,9*i+b-1]);
const key=(i,j)=>i===5?45:9*i+ports[B[i].indexOf(j)]-1;
for(let i=0;i<3;i++)for(let j=3;j<6;j++)H.push([key(i,j),key(j,i)]);
const A=Array.from({length:46},()=>[]);
H.forEach(([a,b],i)=>{A[a].push([b,i]);A[b].push([a,i]);});
check(H.length===69&&A.every(x=>x.length===3),"46-vertex graph not cubic");
for(let a=0;a<H.length;a++)for(let b=a+1;b<H.length;b++){
 const queue=[0], seen=new Set(queue);
 for(const u of queue)for(const [v,j] of A[u])if(j!==a&&j!==b&&!seen.has(v)){queue.push(v);seen.add(v);}
 check(queue.length===46,"construction has a two-edge cut");
}
check(18+10>27,"no odd-cycle separation");
for(let n=6;n<=200;n+=2){
 const a=3*n-1,b=4*n-1, f=16*b-21*a; // p=a/b, f-cross=f/(2a)
 const R=Math.max(33,3*(n+1));
 check(9*f<=8*a&&f>=0,"invalid detour probability"); // external-when-available coin=3f/(4a)
 check(48*b-21*a-f===32*b,"wrong internal budget"); // 16-p*(7+2f-cross/3)
 check(3*a*n+f*n+6*(b-a)*(n-1)===4*n*b,"wrong external budget");
 const bmin=5*a; // common denominator 18b
 const bneed=4*b+(R*(4*a-3*b))/3;
 check(bmin>=Math.max(0,bneed),"insufficient odd mark rate");
 if(process.argv.includes("--negative"))check(bmin>=Math.max(0,4*b+(20*(4*a-3*b))/3),"reject too-narrow odd rate");
}
console.log("PASS balanced-cover obstruction and Petersen-fragment repair");
