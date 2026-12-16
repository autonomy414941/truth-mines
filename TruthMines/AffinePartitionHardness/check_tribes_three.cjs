"use strict";

// Exhaustive six-bit affine-flat enumeration. Main proof and pruning-free
// reconstruction argument are in README.md; this is just the finite check.
function exactTribesThree(){const N=64, B=x=>1n<<BigInt(x), positive=x=>[0,2,4].some(i=>!(x>>i&3));const pts=Array.from({length:N},(_,i)=>i).filter(positive);const mask=xs=>xs.reduce((b,x)=>b|B(x),0n); const groups=[new Map([[1n,[0]]])];for(let d=1;d<=5;d++){const h=new Map;for(const U of groups[d-1].values()){const um=mask(U);for(let y=1;y<N;y++)if(!(um&B(y))){const span=U.concat(U.map(x=>x^y));h.set(mask(span),span);}}groups.push(h);}
const flats=[];for(const G of groups){const f=new Map;for(const U of G.values())for(const y of pts){const A=U.map(x=>x^y);if(A.every(positive))f.set(mask(A),A);}flats.push(f);}
const used=[...flats[3].keys()];let four=0;for(let i=0;i<used.length;i++)for(let j=i+1;j<used.length;j++){if(used[i]&used[j])continue;const xy=used[i]|used[j];for(let k=j+1;k<used.length;k++){if(xy&used[k])continue;const xyz=xy|used[k];for(let l=k+1;l<used.length;l++)if(!(xyz&used[l]))four++;}}
let size16s=0, fiveOthers=0;
for(const m of flats[4].keys()){size16s++;const left=mask(pts)&~m;const F=flats.map(G=>[...G.keys()].filter(z=>(left&z)===z));
for(const X of F[3])for(let i=0;i<F[2].length;i++){if(X&F[2][i])continue;const ab=X|F[2][i];for(let j=i+1;j<F[2].length;j++){if(ab&F[2][j])continue;const abc=ab|F[2][j];for(let k=j+1;k<F[2].length;k++)if(!(abc&F[2][k]))fiveOthers++;}}
}
let two8=0;for(const m of flats[4].keys()){const F=used.filter(z=>!(m&z));for(let i=0;i<F.length;i++)for(let j=i+1;j<F.length;j++)if(!(F[i]&F[j]))two8++;}
return{points:pts.length, counts:flats.map(g=>g.size), four,two8,fiveOthers,size16s};}
const r=exactTribesThree();
if(r.points!==37 || r.counts.join(",")!=="37,666,1092,117,3,0" ||
   r.four!==0 || r.two8!==0 || r.fiveOthers!==0) {
  throw new Error("unexpected affine-flat family: "+JSON.stringify(r));
}
console.log(JSON.stringify(r));
