'use strict';
// Coordinates in (a sqrt(3)+b sqrt(11), c+d sqrt(33))/12.
const P=[[0,0,0,0],[12,0,0,0],[6,0,6,0],[6,0,-6,0],
         [10,0,0,-2],[5,1,5,-1],[5,-1,-5,-1],
         [10,0,0,2],[5,-1,5,1],[5,1,-5,1]];
const weights=[1172,1172,2344,1172,2344,2344,7991,586,0,0,7991,0,553,
               -1725,8577,7991,0,-586,-586,8577,8577,7991,586,0,0,0,0,
               0,7991,0,-586,-586,0,0,0,8577,7991,0,-1725,553,0,-2279,0,8577,8577];
const Z=[],classWeights=new Map();
for(let i=1;i<10;i++)for(let j=0;j<i;j++){
  const [a,b,c,d]=P[i].map((x,l)=>x-P[j][l]);
  const u=3*a*a+11*b*b+c*c+33*d*d,v=2*(a*b+c*d),key=u+','+v,k=Z.length;
  Z.push([i,j]);classWeights.set(key,(classWeights.get(key)||0)+weights[k]);
}
const pairs=[...classWeights].filter(([,w])=>w!==0);
const target=[['432,0',17154],['144,0',93974],['48,0',-66],['168,-24',-3450],
              ['168,24',-1172],['232,-40',-2279]];
if(pairs.length!==target.length||target.some(([k,w])=>classWeights.get(k)!==w))throw Error('Length class');
const colors=[];
for(let j=0;j<59049;j++){
  let q=j;for(let i=0;i<10;i++){colors[i]=q%3;q=Math.floor(q/3);}
  let score=0;
  for(let k=0;k<Z.length;k++)if(colors[Z[k][0]]===colors[Z[k][1]])score+=weights[k];
  if(score<13703)throw Error('Color score');
}
const C=10n**12n,U=65536n,T=144n*C,D=4n*T*U*U,K=5744562646538n,F=[1n];
if (!(K*K<33n*C*C && (K+1n)**2n>33n*C*C)) throw Error('Square root interval');
for(let i=1;i<=128;i++)F.push(F.at(-1)*BigInt(i));
const poly=m=>Array.from({length:m+1},(_,i)=>(i%2?-1n:1n)*D**BigInt(m-i)*(F[m]/F[i])**2n);
const A=poly(128),B=poly(127),DA=D**128n*F[128]**2n,DB=D**127n*F[127]**2n,W=DA*DB;
function H(C,z){let s=0n;for(let i=C.length-1;i>=0;i--)s=s*z+C[i];return s;}
const negative=pairs.filter(([,w])=>w<0).map(([k,w])=>{const [a,b]=k.split(',').map(BigInt);return [a*C+b*K,BigInt(-w)];});
negative.push([T,6022n]);
const caps=[132n,150n,84n,290n,100n];
let tail=17154n*77n;
if (3n*77n**4n<=100n**4n) throw Error('Positive tail coefficient');
for(let i=0;i<negative.length;i++){
  const [d,w]=negative[i],cap=caps[i];
  if((d-40n)*cap**4n<=T*100n**4n&&d!==T)throw Error('Negative tail coefficient');
  tail+=w*cap;
}
if(tail>=32100n*100n||32100n**2n>=4170n**2n*60n)throw Error('Tail comparison');
function Q(j){
  const z=j*j;let v=0n;for(const [d,w] of negative)v+=w*H(B,d*z);
  return 17154n*DB*H(A,3n*T*z)-DA*v;
}
const stack=[[0n,40n*U]];let intervals=0;
while(stack.length){
  const [a,b]=stack.pop(),m=(a+b)/2n,r=b-m;intervals++;
  if(100n*U*Q(m)+49000n*100n*r*W<=416999n*U*W)continue;
  if(b-a<=1n)throw Error('Bessel interval at '+m);
  stack.push([a,m],[m,b]);
}
if(7151n*28290n<=2639n*74997n)throw Error('Final rational improvement');
console.log('PASS: 59049 colorings and '+intervals+' exact Bessel interval checks.');
