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
for (let k=0;k<2187;k++) {
  let j=k, colors=[];
  for(let i=0;i<7;i++){colors.push(j%3);j=Math.floor(j/3);}
  let value=0;
  for (const [a,b,unit] of pairs) if(colors[a]===colors[b]) value+=unit?-1:1;
  if(value>3) throw Error('Moser nonedge inequality');
}

const C=1_000_000_000_000n,U=4096n,T=6n*C,D=4n*T*U*U,K=5744562646538n;
if (!(K*K<33n*C*C && (K+1n)**2n>33n*C*C)) throw Error('Square root interval');
// If s is the squared distance, approximate it by d/T.
const dist=type.map(([a,b,m])=>[BigInt(a)*C+BigInt(b)*K,BigInt(m)]);
let tailWeight=1448n*77n+86n*100n;
if (3n*77n**4n<=100n**4n) throw Error('First tail coefficient');
for(let i=0;i<dist.length;i++){
  const [d,m]=dist[i],cap=BigInt(type[i][3]);
  if ((d-1n)*cap**4n<=T*100n**4n) throw Error('Nonedge tail coefficient');
  tailWeight+=100n*m*cap;
}
// A tail coefficient below 23, with pi>3 and r>=32, bounds the tail below 3.65.
if (tailWeight>=23n*10000n || 23n**2n*100n**2n>=365n**2n*48n) throw Error('Tail bound');
const fact=[1n];for(let i=1;i<=100;i++)fact.push(fact.at(-1)*BigInt(i));
const F=m=>Array.from({length:m+1},(_,i)=>(i%2?-1n:1n)*D**BigInt(m-i)*(fact[m]/fact[i])**2n);
const A=F(100),B=F(99),DA=D**100n*fact[100]**2n,DB=D**99n*fact[99]**2n,W=50n*DA*DB;
function H(A,z){let v=0n;for(let i=A.length-1;i>=0;i--)v=v*z+A[i];return v;}
function upper(j){
  const z=j*j;let w=43n*H(B,T*z);
  for(const [d,m] of dist) w+=50n*m*H(B,d*z);
  return 724n*DB*H(A,3n*T*z)-DA*w;
}
const stack=[[0n,32n*U]];let count=0;
while(stack.length){
  const [a,b]=stack.pop(),m=(a+b)/2n,r=b-m,v=upper(m);count++;
  // Normalized target 3.649999; 1e-6 slack for squared distance substitution.
  if(1_000_000n*U*v+44n*1_000_000n*r*W<=3_649_999n*U*W)continue;
  if(b-a<=1n)throw Error('Bessel covering interval at '+m);
  stack.push([a,m],[m,b]);
}
if(392n*825270n<=75253n*4213n) throw Error('Final rational comparison');
console.log('PASS: 2187 colorings and '+count+' exact Bessel interval checks.');
