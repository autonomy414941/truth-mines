'use strict';
// Algebraic coordinates in the basis (a sqrt(3)+b sqrt(11), c+d sqrt(33))/12.
const points = [
  [0,0,0,0], [12,0,0,0], [6,0,6,0], [6,0,-6,0],
  [10,0,0,2], [5,-1,5,1], [5,1,-5,1],
];
const pairs = [], multiplicities = new Map();
for (let i=0;i<7;i++) for (let j=0;j<i;j++) {
  const [a,b,c,d] = points[i].map((x,k)=>x-points[j][k]);
  // The pairwise squared distance is (u+v sqrt(33))/6.
  const u = (3*a*a+11*b*b+c*c+33*d*d)/24, v=2*(a*b+c*d)/24;
  if (!Number.isInteger(u) || !Number.isInteger(v)) throw Error('Distance denominator');
  const key = u+','+v, unit = u===6 && v===0;
  pairs.push([i,j,unit]);
  multiplicities.set(key, (multiplicities.get(key) || 0)+1);
}
const type = [[7,-1,1,150],[2,0,2,132],[9,-1,2,117],
              [7,1,1,84],[9,1,2,81],[18,0,2,76]];
if (multiplicities.size!==7 || multiplicities.get('6,0')!==11 ||
    type.some(([a,b,m])=>multiplicities.get(a+','+b)!==m)) throw Error('Distance table');
const weights=[90,94,99,95,100,99,5,5,-4,-5,10,-5,-9,-10,15,9,-4,-9,-9,14,14];
for (let k=0;k<2187;k++) {
  let j=k, colors=[];
  for(let i=0;i<7;i++){colors.push(j%3);j=Math.floor(j/3);}
  let value=0;
  for (let i=0;i<pairs.length;i++) {
    const [a,b]=pairs[i];
    if(colors[a]===colors[b]) value+=weights[i];
  }
  if(value<81) throw Error('Weighted Moser inequality');
}

const C=1_000_000_000_000n,U=65536n,T=6n*C,D=4n*T*U*U,K=5744562646538n;
if (!(K*K<33n*C*C && (K+1n)**2n>33n*C*C)) throw Error('Square root interval');
// If s is the squared distance, approximate it by d/T.
// Recheck the length-class weight sums in the proof.
const classWeights=new Map();
for(let i=0;i<pairs.length;i++){
  const [j,k]=pairs[i], [a,b,p,q]=points[j].map((x,l)=>x-points[k][l]);
  const key=((3*a*a+11*b*b+p*p+33*q*q)/24)+','+(2*(a*b+p*q)/24);
  classWeights.set(key,(classWeights.get(key)||0)+weights[i]);
}
const expected=[['6,0',554],['18,0',95],['7,-1',-9],['2,0',-18],
                ['9,-1',-8],['7,1',-10],['9,1',-10]];
if (classWeights.size!==7 || expected.some(([d,w])=>classWeights.get(d)!==w)) {
  throw Error('Length-class weight sums');
}
const dist=[[7n*C-K,9n],[2n*C,18n],[9n*C-K,8n],[7n*C+K,10n],[9n*C+K,10n]];
// Ignoring cancellation, tail coefficient is below 168.
if (3n*77n**4n<=100n**4n || (T/5n)*150n**4n<=T*100n**4n ||
    dist.some(([d])=>5n*(d-1n)<=T) || 168n**2n*100n**2n>=2823n**2n*48n) {
  throw Error('Tail comparison');
}
const fact=[1n];for(let i=1;i<=100;i++)fact.push(fact.at(-1)*BigInt(i));
const F=m=>Array.from({length:m+1},(_,i)=>(i%2?-1n:1n)*D**BigInt(m-i)*(fact[m]/fact[i])**2n);
const A=F(100),B=F(99),DA=D**100n*fact[100]**2n,DB=D**99n*fact[99]**2n,W=5n*DA*DB;
function H(A,z){let v=0n;for(let i=A.length-1;i>=0;i--)v=v*z+A[i];return v;}
function upper(j){
  const z=j*j;let w=59n*H(B,T*z);
  for(const [d,m] of dist) w+=5n*m*H(B,d*z);
  return 475n*DB*H(A,3n*T*z)-DA*w;
}
const stack=[[0n,32n*U]];let count=0;
while(stack.length){
  const [a,b]=stack.pop(),m=(a+b)/2n,r=b-m,v=upper(m);count++;
  // Normalized target 28.229999; 1e-6 slack for squared distance substitution.
  if(1_000_000n*U*v+275n*1_000_000n*r*W<=28_229_999n*U*W)continue;
  if(b-a<=1n)throw Error('Bessel covering interval at '+m);
  stack.push([a,m],[m,b]);
}
if(2639n*4213n<=392n*28290n) throw Error('Final rational comparison');
console.log('PASS: 2187 colorings and '+count+' exact Bessel interval checks.');
