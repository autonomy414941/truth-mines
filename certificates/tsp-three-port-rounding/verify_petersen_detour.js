"use strict";
function ensure(ok,msg){if(!ok)throw Error(msg);}
function* perms(a){
 if(!a.length){yield [];return;}
 for(let i=0;i<a.length;i++)for(const p of perms(a.filter((_,j)=>i!==j)))yield [a[i],...p];
}
function deletionHall(pattern, states=null){
 for(let T=1;T<16;T++){
   let supply=0;
   for(const marks of states||Array.from({length:8},(_,s)=>pattern.map(x=>(x+s)%8).sort((a,b)=>a-b))){
     for(let j=0;j<marks.length;j++){
       const end=marks[(j+1)%marks.length]+(j+1===marks.length?8:0);
       let ok=false;
       for(let e=marks[j];e<end;e++)if(e%2===0&&((T>>((e%8)/2))&1))ok=true;
       supply+=Number(ok);
     }
   }
   const size=T.toString(2).replace(/0/g,"").length;
   ensure(3*supply>=2*(states?.length||8)*size,"optional deletion demand fails");
 }
}
if(process.argv.includes("--negative"))deletionHall([0,1,2,3]);
deletionHall([0,2,4,6]);
deletionHall(null,[[0,2,4,6],[1,3,5,7],[0,3]]);
const masks=[3,12,17,6,24,20,18,10,9,5], c=[1,2,3,4,9,7,5,8,6];
const walk=c.map((v,i)=>[v,c[(i+1)%9]]).concat([[1,0],[0,1]]);
const tree=c.slice(0,-1).map((v,i)=>[v,c[i+1]]).concat([[1,0]]);
const adj=masks.map(x=>masks.map((y,i)=>x&y?-1:i).filter(i=>i>=0));
function hamilton(v,seen){
 if(seen===1023)return Number(adj[v].includes(0));
 return adj[v].filter(w=>(seen>>w&1)===0).reduce((s,w)=>s+hamilton(w,seen|1<<w),0);
}
ensure(hamilton(0,1)===0,"unexpected Hamilton cycle");
for(let S=1;S<1023;S++){
 let n=0;
 for(let i=0;i<10;i++)if(S>>i&1)for(const j of adj[i])if(!(S>>j&1))n++;
 ensure(n>=3,"thin quotient cut below three");
}
const odds=new Int32Array(100),evens=new Int32Array(100);
for(const p of perms([0,1,2,3,4])){
 const im=masks.map(m=>masks.indexOf(p.reduce((a,b,i)=>a|((m>>i&1)<<b),0)));
 for(const [arc,counts] of [[walk,odds],[tree,evens]])for(const [u,v] of arc){
   ensure(adj[u].includes(v)&&adj[im[u]].includes(im[v]),"invalid directed edge");
   counts[im[u]*10+im[v]]++;
 }
}
for(let i=0;i<100;i++){
 const e=adj[Math.floor(i/10)].includes(i%10);
 ensure(odds[i]===(e?44:0)&&evens[i]===(e?36:0),"failed exact marginal");
 if(e)ensure(2*odds[i]+2*evens[i]===160,"thin budget not saturated");
}
console.log("PASS Petersen detour support and optional-deletion Hall replay");
