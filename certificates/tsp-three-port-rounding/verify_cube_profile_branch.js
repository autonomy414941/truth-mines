"use strict";
function check(ok,msg){if(!ok)throw Error(msg);}
const E=[[0,4],[0,5],[0,7],[1,5],[1,6],[1,4],[2,6],[2,7],[2,5],[3,7],[3,4],[3,6]], oldBad=[[0,3,11,7],[0,4,9,8],[1,4,10,7],[1,5,9,6],[2,3,10,6],[2,5,11,8]], newGood=[[[0,3,6,9],[2,5,8,12,13],1],[[0,3,7,11],[2,6,10,11,14],1],[[0,4,8,9],[3,7,8,11,14],1],[[1,4,7,10],[0,3,6,9,13],2],[[1,5,6,9],[0,4,5,8,14],1],[[2,3,6,10],[1,2,5,9,11],1],[[2,5,8,11],[1,4,7,10,12],2]];
const C=Array.from({length:8},(_,u)=>E.flatMap(([a,b],j)=>u===a?[[b,j]]:u===b?[[a,j]]:[]));
const all=[];function go(i,m,es){if(i===4){all.push(es);return;}for(const [v,e] of C[i])if(!(m>>v&1))go(i+1,m|1<<v,[...es,e]);}go(0,0,[]);
check(all.length===9,"cube matching census");
function inc(F,u,j){return F.flatMap(([a,b],k)=>k!==j&&(a===u||b===u)?[k]:[]);}
function profile(F,S,d,j,bound,exact=false){
 let [u,v]=F[j],U=inc(F,u,j),V=inc(F,v,j);
 let p=Array(4).fill(0),z=0;for(const [m,w] of S){
   if(m.includes(j)){z+=w;continue;}
   const a=U.findIndex(i=>m.includes(i)),b=V.findIndex(i=>m.includes(i));
   check(a>=0&&b>=0,"expected matching state");
   p[2*a+b]+=w;
 }
 check(z*3===d,"wrong matching marginal");
 check(p.every(x=>exact?6*x===d:9*x>=bound*d),"wrong profile bound");
 return p;
}
for(let j=0;j<12;j++)profile(E,oldBad.map(m=>[m,1]),6,j,1,true);
const fixed=new Set();
for(let e of [0,1,2])for(let a of inc(E,0,e))for(let b of inc(E,E[e][1],e)){
 const sub=all.filter(m=>m.includes(a)&&m.includes(b));if(sub.length===1)fixed.add(sub[0].slice().sort((a,b)=>a-b).join());
}
check(fixed.size===6&&oldBad.every(m=>fixed.has(m.slice().sort((a,b)=>a-b).join())),"centered law not forced");
const roots=[0,4], U=inc(E,0,0), V=inc(E,4,0), F=[], map=[];
const rel=[-1,0,1,2,-1,3,4,5];
for(let j=1;j<E.length;j++){
 const f=u=>u===0?6+U.indexOf(j):u===4?8+V.indexOf(j):rel[u];
 map[j]=F.length;F.push(E[j].map(f));
}
const off=F.length;for(let a=0;a<2;a++)for(let b=0;b<2;b++)F.push([6+a,8+b]);
const center=oldBad.filter(m=>m.includes(0));
function data(j,m){const z=E[j][1], k=inc(E,z,j).findIndex(x=>m.includes(x)), l=U.indexOf(j)^V.findIndex(x=>!m.includes(x));return [l,k];}
const H1=[0,0,0,0], H2=[0,0,0,0];for(const m of oldBad)if(!m.includes(0)){if(!m.includes(1)){const [a,b]=data(1,m);H1[2*a+b]++;}if(!m.includes(2)){const [a,b]=data(2,m);H2[2*a+b]++;}}
check(H1.join()==="1,0,0,1"&&H2.join()==="0,1,1,0"&&center.every(m=>data(1,m)[1]===data(2,m)[1]),"branch obstruction differs");
if(process.argv.includes("--negative"))newGood[0][2]++;
for(const [m,x,w] of newGood){
 check(w>0&&Number.isInteger(w)&&all.some(p=>p.join()===m.join()),"bad old state");
 const prev=x.filter(i=>i<off), want=m.filter(i=>i!==0).map(i=>map[i]);
 check(prev.join()===want.join(),"old matching not retained");
 const d=Array(10).fill(0);for(let i of x){let [u,v]=F[i];d[u]++;d[v]++;}
 check(d.every(k=>k===1),"bad new state");
}
check(newGood.reduce((s,r)=>s+r[2],0)===9,"wrong certificate weight");
for(let j=0;j<12;j++)profile(E,newGood.map(([m,x,w])=>[m,w]),9,j,1);
for(let j=0;j<15;j++)profile(F,newGood.map(([m,x,w])=>[x,w]),9,j,1);
console.log("PASS unique-center obstruction and eligible cube repair");
