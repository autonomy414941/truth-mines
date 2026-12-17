const I=[0,1,10,11], Z=s=>s%10+16*Math.floor(s/10);
const add=(a,b,s=1n)=>{let c={...a};for(let k in b){let v=(c[k]||0n)+s*b[k];if(v)c[k]=v;else delete c[k];}return c};
const cv=(a,b)=>{let c={};for(let i in a)for(let j in b)c[+i+ +j]=(c[+i+ +j]||0n)+a[i]*b[j];return c};
let Q=Array.from({length:45},()=>({})),W=Q.map(()=>I.map(()=>({}))),K=Q.map(()=>Array.from({length:16},()=>({})));
for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++)for(let l=0;l<4;l++){let z=I[i]+I[j]+I[k]+I[l],e=(i===3)+(j===3)+(k===3)+(l===3), p={[e]:1n};Q[z]=add(Q[z],p);W[z][i]=add(W[z][i],p);K[z][4*i+j]=add(K[z][4*i+j],p);}
let types=[],A=I.slice(0,3).map((_,i)=>I.slice(0,3).map((_,j)=>{let P={};for(let [z,q] of Q.entries()){let num=add(cv(W[z][i],W[z][j]),cv(Q[z],K[z][4*i+j]),-1n);if(!Object.keys(num).length)continue;let E=Object.keys(q).map(Number),v=E[0],key=Object.values(q).map(String).join(","),id=types.indexOf(key);if(id<0)id=types.push(key)-1;P[Z(z)]={};for(let k in num)P[Z(z)][(+k-2*v)+64*v+1024*4**id]=num[k]}return P}));
function mul(A,B){let c={};for(let i in A)for(let j in B)c[+i+ +j]=add(c[+i+ +j],cv(A[i],B[j]));return c;}
function plus(A,B,sgn){let c={...A};for(let k in B)c[k]=add(c[k],B[k],sgn);return c;}
let P=A[0][0],E=plus(mul(P,A[1][1]),mul(A[0][1],A[1][0]),-1n),D={};for(let [i,j,k,h] of [[0,1,2,1n],[1,2,0,1n],[2,0,1,1n],[0,2,1,-1n],[1,0,2,-1n],[2,1,0,-1n]])D=plus(D,mul(mul(A[0][i],A[1][j]),A[2][k]),h);
const X=[P,E,D].map(M=>Object.values(M).filter(p=>Object.keys(p).length).map(poly=>Object.entries(poly).map(([k,c])=>[+k%64,Math.floor(+k/64)%16,types.map((_,i)=>Math.floor(+k/(1024*4**i))%4),Number(c)])));
const R=1n<<48n, down=(x,y)=>x*y/R, up=(x,y)=>(x*y+R-1n)/R, ceil=(x,y)=>(x+y-1n)/y;
function sqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function roots(x){let L=[x], H=[x];for(let i=1;i<=12;i++){L.push(sqrt(L[i-1]*R));H.push(sqrt(H[i-1]*R)+1n)}return [L,H];}
const U=4096;function pwr(W,e,high){let mul=high?up:down, vv=W[+high], v=R;for(let k=Math.floor(e/U);k;k--)v=mul(v,vv[0]);for(let i=1,bit=U/2;bit>=1;bit>>=1,i++)if(e&bit)v=mul(v,vv[i]);return v;}
let nodes=0,depth=0,fail=0;
for(let [index,p0] of X[2].entries()){if(!p0.some(x=>x[3]<0))continue;let pmin=Math.min(...p0.map(x=>x[0])),qmin=Math.min(...p0.map(x=>x[0]+x[1])),p=p0.map(([u,v,ds,c])=>[u-pmin,v-qmin+pmin,ds,BigInt(c)]);if(!p.some(x=>x[0]===0&&x[1]===0))throw Error("missing common valuation");
const polys=types.map(x=>x.split(",").map(BigInt));const poly=(cs,t,hi)=>cs.reduceRight((v,c)=>c*R+(hi?up:down)(v,t),0n);
let todo=[[0n,R,0,U,0]];while(todo.length){let [l,h,a,b,k]=todo.pop();nodes++;depth=Math.max(k,depth);let L=roots(l),H=roots(h), inv=polys.map(cs=>[R*R/pwr(roots(poly(cs,h,true)),2*U-a,true),ceil(R*R,pwr(roots(poly(cs,l,false)),2*U-b,false))]);let sum=0n;for(let [u,v,ds,c] of p){let hi=c<0n, mul=hi?up:down;const expo=u*U+v*(hi?(v<0?b:a):(v<0?a:b));let z=pwr(hi?H:L,expo,hi);for(let [i,d] of ds.entries())for(let j=0;j<d;j++)z=mul(z,inv[i][+hi]);sum+=z*c;}
if(sum>0n)continue;if(k>=26){console.log({fail:index,t:[Number(l)/Number(R),Number(h)/Number(R)],a,b,sum:String(sum)});fail++;break;}
if((k%2===0||b-a<2)&&h-l>1n){let m=(l+h)/2n;todo.push([l,m,a,b,k+1],[m,h,a,b,k+1]);}else{let m=(a+b)/2;todo.push([l,h,a,m,k+1],[l,h,m,b,k+1]);}}}console.log({nodes,depth,fail});
if(fail)process.exit(1);
