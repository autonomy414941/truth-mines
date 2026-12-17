// The floating-point choices only propose rational intervals.
// Every proposed interval and the final lower bound are checked exactly.
"use strict";
function runCert(N){
 const x=.92367775,Q=10n**12n,S=10n**28n;
 const sine=new Map(),fac=[1n], qp=[1n];
 for(let k=1;k<=23;k++){fac.push(fac.at(-1)*BigInt(k));qp.push(qp.at(-1)*Q)}
 function sin(n){if(sine.has(n))return sine.get(n);if(n<0n||n>Q)throw Error("domain");let l=0n,h=0n,w=n;for(let k=0;k<=10;k++,w*=n*n){let z=S*w/(fac[2*k+1]*qp[2*k+1]);if(k&1){l-=z+1n;h-=z;}else{l+=z;h+=z+1n}}l-=S*w/(fac[23]*qp[23])+1n;let r=[l,h];sine.set(n,r);return r;}
 const down=t=>BigInt(Math.floor(t*Number(Q)))-2n,up=t=>BigInt(Math.ceil(t*Number(Q)))+2n;
 let A=0n,B=0n,used=0;
 for(let k=0;k<N;k++){
  let y=(k+.5)/(8*N),ys=[y,.5-y,.25-y,.25+y], uv=ys.map(t=>[Math.asin(t),Math.asin(.75-t)]);
  function der(a,p){const [u,v]=uv[p], c=2*x-a;return Math.max(u-Math.acos(a),0)+Math.max(Math.acos(c)-v,0);}
  let a=2*x-1,b=1;
  for(let j=0;j<36;j++){let d=(a+b)/2;if(der(d,0)+der(d,1)-der(2*x-d,2)-der(2*x-d,3)>0)b=d;else a=d;}
  const r=(a+b)/2;
  const indices=[k,4*N-k-1,2*N-k-1,2*N+k].map(BigInt),items=[];
  for(let j=0;j<4;j++){let y0=Number(indices[j])/(8*N),w=j<2?r:2*x-r;
    let L1=up(Math.acos(w)),R1=down(Math.asin(y0)),L2=up(Math.asin(.75-y0)),R2=down(Math.acos(2*x-w));
    if(R1>L1)items.push([j,0,L1,R1]);if(R2>L2)items.push([j,1,L2,R2]);}
  const total=[0n,0n];for(const [j,i,a,b] of items)total[j>>1]+=b-a;
  const excess=total[0]>total[1]?0:1;let rem=total[excess]-total[excess^1];
  for(const o of items){if((o[0]>>1)!==excess)continue;let d=o[3]-o[2];if(d>rem)d=rem;if(o[1])o[3]-=d;else o[2]+=d;rem-=d;}
  if(rem)throw Error("balance");
  for(const [j,i,a,b] of items){if(b===a)continue;used++;let [al,ah]=sin(a),[bl,bh]=sin(b),y0=indices[j],DD=BigInt(8*N);if(i===0){if(bh*DD>y0*S)throw Error("height1");B+=al-bh;if(j>=2)A+=2n*(b-a);}else{if(al*DD<(BigInt(6*N)-y0)*S)throw Error("height2");B+=bl-ah;if(j<2)A-=2n*(b-a);}}
 }
 // F(x)>=A/(8N Q)*x+B/(8N S), so use the endpoint with smallest B/x.
 const K=B>0n?10n:9n;
 const numerator=K*A*(S/Q)+10n*B, denominator=K*BigInt(8*N)*S;
 return {N,used,A:A.toString(),B:B.toString(),numerator:numerator.toString(),denominator:denominator.toString(),boundApprox:Number(numerator)/Number(denominator)*4/Math.PI,
 // 355/113>pi, verify bound at exactly 4.07e-6.
 bound407:numerator*452n*100000000n>=407n*denominator*355n};
}
const result = runCert(32768);
if (!result.bound407) throw new Error("did not certify the defect lower bound");
console.log(JSON.stringify(result, null, 2));
