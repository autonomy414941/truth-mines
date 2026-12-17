'use strict';

// Directed fixed-point intervals, using only integer arithmetic for decisions.
const S = 2n ** 2048n;
function floor(a,b) {
  if (b<=0n) throw Error('nonpositive denominator');
  return a>=0n ? a/b : -((-a+b-1n)/b);
}
const ceil=(a,b)=>-floor(-a,b);
function root(n,k) {
  if(n<0n) throw Error('negative radicand');
  if(n<2n) return n;
  let x=1n << BigInt(Math.ceil(n.toString(2).length/Number(k)));
  for(;;) {
    const y=((k-1n)*x+n/(x**(k-1n)))/k;
    if(y>=x) return x;
    x=y;
  }
}
const sub=(a,b)=>[a[0]-b[1],a[1]-b[0]];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
function mul(a,b) {
  const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]
    .sort((x,y)=>x<y?-1:x>y?1:0);
  return [floor(v[0],S),ceil(v[3],S)];
}
function div(a,b) {
  if(b[0]<=0n) throw Error('division across zero');
  return [floor(a[0]*S,a[0]>=0n?b[1]:b[0]),
          ceil(a[1]*S,a[1]>=0n?b[0]:b[1])];
}
function choose(n,k) {
  if(k<0||k>n) return 0n;
  let v=1n;
  for(let j=1;j<=k;j++) v=v*BigInt(n+1-j)/BigInt(j);
  return v;
}
function kernel(h,r,p,d,even) {
  const powScale=S**d;
  const roots=Array.from({length:h+1},(_,k)=>root(choose(h,k)**p * powScale,d));
  const q=r/2+1, seq=[];
  for(let i=0;i<q;i++) {
    let lo=0n,hi=0n;
    for(let t=0;t<=h-r;t++) {
      const v=roots[r/2+i+t],w=choose(h-r,t);
      lo+=w*v;
      hi+=w*(v+1n);
    }
    seq.push([lo,hi]);
  }
  const normalized=seq.map(x=>div(x,seq[0]));
  const basis=Array.from({length:even?Math.ceil(q/2):q},(_,i)=>
    even&&i!==q-1-i?[i,q-1-i]:[i]);
  return basis.map(I=>basis.map(J=>{
    let z=[0n,0n];
    for(const i of I) for(const j of J) z=add(z,normalized[Math.abs(i-j)]);
    return z;
  }));
}
function test(matrix) {
  const n=matrix.length,L=Array.from({length:n},()=>Array(n));
  for(let i=0;i<n;i++)for(let j=0;j<=i;j++) {
    let z=matrix[i][j];
    for(let k=0;k<j;k++)z=sub(z,mul(L[i][k],L[j][k]));
    if(z[0]<=0n) return {i,j,negative:z[1]<0n};
    L[i][j]=i===j?[root(S*z[0],2n),root(S*z[1],2n)+1n]:div(z,L[j][j]);
  }
  return null;
}
let count=0;
for(const [h,p,d] of [[4,1n,2n],[8,1n,2n],[16,1n,2n],
                       [32,3n,5n],[64,2n,3n],[128,3n,4n]]) {
  for(let r=h;r>=2;r/=2) {
    const failure=test(kernel(h,r,p,d,false));
    if(failure)throw Error(`positive case failed h=${h}, r=${r}: ${JSON.stringify(failure)}`);
    count++;
  }
}
console.log(`${count} positive interval Gram certificates`);
for(const [h,even,i] of [[32,false,16],[64,false,28],[128,false,54],[32,true,7]]) {
  const got=test(kernel(h,h,1n,2n,even));
  if(!got||!got.negative||got.i!==i||got.j!==i)
    throw Error(`negative case failed h=${h} even=${even}: ${JSON.stringify(got)}`);
  console.log(`strictly negative pivot: h=${h} even=${even} index=${i}`);
}
