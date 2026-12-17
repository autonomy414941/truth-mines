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
// Check the seven nontrivial Hall bounds by their affine coefficients in d.
for(let k=1;k<=9;k++){
  if(k<=4){
    check(7<=11-k,"single boundary-label Hall bound");
  }else if(k<=6){
    check(5<=11-k,"single nonboundary-label Hall bound");
  }else{
    check(8<=(11-k)*(k-5),"external-count Hall bound");
  }
}
console.log("PASS balanced pivot wiring and transport Hall bounds");
