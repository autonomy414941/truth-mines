"use strict";
function check(ok,message){if(!ok)throw Error(message);}
function* permutations(a,i=0){if(i===a.length){yield a.slice();return;}for(let j=i;j<a.length;j++){[a[i],a[j]]=[a[j],a[i]];yield*permutations(a,i+1);[a[i],a[j]]=[a[j],a[i]];}}
function verifyPivot(p,pivot,profile,flip,bad){
 const m=p.length,L=[0],R=[1],A=[];
 const double=(i)=>Number((i<pivot)===(p[i]<p[pivot]))===profile;
 for(let i=0;i<m;i++){
   if(i!==pivot&&!double(i))continue;
   const k=i===pivot?1:2;
   for(let j=0;j<k;j++){const l=2+4*i+2*j,r=l+1;L.push(l);A.push([l,r]);}
 }
 for(const i of p.map((_,j)=>p.indexOf(j)))if(i===pivot||double(i)){
   const r=3+4*i;
   if(i===pivot)R.push(r);
   else R.push(...((flip>>i)&1?[r+2,r]:[r,r+2]));
 }
 for(let phase=0;phase<2;phase++){
   const parent=Array.from({length:2+4*m},(_,i)=>i);
   function find(i){while(parent[i]!==i)i=parent[i];return i;}
   function join(i,j){parent[find(i)]=find(j);}
   for(const [i,j] of A)join(i,j);
   for(const [rim,first] of [[L,phase],[R,phase^profile^Number(bad)]]){
     for(let i=first;i<rim.length;i+=2)join(rim[i],rim[(i+1)%rim.length]);
   }
   check([...L,...R].every(x=>find(x)===find(0)),"disconnected pivot phase");
 }
}
if(process.argv.includes("--negative"))verifyPivot([0,1,2],0,1,0,true);
for(let m of [1,3,5,7]){
 for(const p of permutations(Array.from({length:m},(_,i)=>i))){
  for(let i=0;i<m;i++)for(let c=0;c<2;c++)for(let f of [0,(1<<m)-1,85&((1<<m)-1)])
   verifyPivot(p,i,c,f,false);
 }
}
const triple=new Map();
for(let d=13;d<=16;d++)for(let n=13;n<=d;n++)for(let j=0;j<n;j++){
 const rows=[];
 for(let i=0;i<d;i++)if(Math.max(i*n,j*d)<Math.min((i+1)*n,(j+1)*d))rows.push(i);
 check(rows.length<=3,"overlap exceeds three");
 if(rows.length===3)triple.set([d,n,j].join(","),rows.join(","));
}
check(JSON.stringify([...triple])===JSON.stringify([["15,13,6","6,7,8"],["16,13,4","4,5,6"],["16,13,8","9,10,11"]]),"unexpected triple grid");
const cases=[];
for(let d=13;d<=128;d++)for(let a=3;2*a<=d+1;a++){
  const b=d+1-a,C=d<=14?2:Math.ceil(d/13)+1;
  if(a*(b-5)<=8*C)cases.push([d,a,b]);
}
check(JSON.stringify(cases)===JSON.stringify([[13,7,7],[15,3,13],[15,8,8]]),"unexpected Hall boundary");
console.log("PASS balanced pivot wiring and grid boundary cases");
