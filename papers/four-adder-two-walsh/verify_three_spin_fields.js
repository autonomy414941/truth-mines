"use strict";
// Exact certificate for the three-bit single-parity family, alpha=3/2.
const n=3,K=13**n,V=5**n,E=[1,13,169];
function bw(n,k){let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n+1-i)/BigInt(i);return a;}
function trans(F){for(let j=0;j<n;j++){let G=Array(K).fill(0n),p=E[j];for(let i=0;i<K;i++)if(F[i]){let k=Math.floor(i/p)%13;for(let a=0;a<=k;a++)G[i-(k-a)*p]+=F[i]*bw(k,a);}F=G}return F;}
// The right-hand coefficient polynomial comes from six rows; its common
// denominator 8^6 is applied only after the exact convolution.
let pol=[Array(K).fill(0n)];pol[0][0]=1n;
for(let h=0;h<6;h++){let N=Array.from({length:h+2},()=>Array(K).fill(0n));for(let o=0;o<pol.length;o++)for(let t=0;t<K;t++)if(pol[o][t])for(let x=0;x<8;x++){let j=t,sg=1;for(let i=0;i<3;i++){let b=(x>>i)&1;j+=2*b*E[i];sg*=2*b-1}N[o][j]+=pol[o][t];N[o+1][j]+=pol[o][t]*BigInt(sg);}pol=N}
const F=pol.map(trans);
const D=2n**47n,N=2n**18n, v0=(x)=>BigInt(x)*D, fd=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),cu=(x,y)=>-fd(-x,y);
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[1],a[1]-b[0]],mul=(a,b)=>{let p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fd(p.reduce((a,b)=>a<b?a:b),D),cu(p.reduce((a,b)=>a>b?a:b),D)]};
const ev=(p,x)=>p.reduceRight((s,v)=>add(mul(s,x),Array.isArray(v)?v:[v,v]),[0n,0n]);
function rs(x){if(x<=0n)return 0n;let a=0n,b=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(b-a>1n){let m=(a+b)>>1n;if(m*m<=x)a=m;else b=m}return b*b===x?b:a}
const sq=(r)=>[rs(r[0]*D),rs(r[1]*D)+1n];
const KC=[[1,4,6,4,1],[-1,-2,0,2,1],[1,0,-2,0,1],[-1,2,0,-2,1],[1,-4,6,-4,1]];
const coeff=[1n,4n,6n,4n,1n];
const Vp=Array.from({length:V},(_,y)=>{
  let k=[y%5,Math.floor(y/5)%5,Math.floor(y/25)];
  const den=k.reduce((s,j)=>s*BigInt(KC[0][j]),1n);
  const p=KC.map((row,i)=>{const a=coeff[i]*D*k.reduce((s,j)=>s*BigInt(row[j]),1n);return [fd(a,den),cu(a,den)]});
  return {p,q:sq([v0(den**3n),v0(den**3n)]),t:k.map(x=>3*x)};
});
const PP=[];for(let i=0;i<13;i++)for(let j=i;j<13;j++)for(let k=j;k<13;k++) if(k>=2||i===1&&j===1&&k===1){let z=i+13*j+169*k;PP.push({i,j,k,z,f:F.map(f=>f[z]*(D/N)),c:Vp.map(({t})=>v0(bw(t[0],i)*bw(t[1],j)*bw(t[2],k)))})}
function table(interval,der){const Y=Vp.map(({p,q})=>{let v=ev(p,interval);v[0]=v[0]<0n?0n:v[0];let a=sq(v);const val=mul(q,mul(v,a));const derVal=der?mul(q,mul([3n*D/2n,3n*D/2n],mul(ev(p.slice(1).map((v,i)=>(Array.isArray(v)?v.map(w=>w*BigInt(i+1)):v*BigInt(i+1))),interval),a))):[0n,0n];return {val,derVal}});return {Y,S:Y.reduce((s,y)=>add(s,y.val),[0n,0n]),T:Y.reduce((s,y)=>add(s,y.derVal),[0n,0n])}}
function cmp(p,x,v,der=false){let {Y,S,T}=v;const cov=ev(p.f,x);if(der)return Y.reduce((s,y,i)=>add(s,mul(y.derVal,minus([p.c[i],p.c[i]],cov))),[0n,0n])[0]-mul(S,ev(p.f.slice(1).map((v,i)=>(Array.isArray(v)?v.map(w=>w*BigInt(i+1)):v*BigInt(i+1))),x))[1];return Y.reduce((s,y,i)=>add(s,mul(y.val,minus([p.c[i],p.c[i]],cov))),[0n,0n])[0]}

const Zint=add([v0(18),v0(18)],mul([v0(6),v0(6)],sq([v0(6),v0(6)])));
const Z3=mul(Zint,mul(Zint,Zint));
const canon=Array.from({length:K},(_,i)=>{let a=[i%13,(i/13|0)%13,i/169|0].sort((a,b)=>a-b);return a[0]+13*a[1]+169*a[2]});
function bounds(x){let {Y}=table(x,false);const val=Y.map(o=>o.val[0]);let G=Array(K).fill(0n);
for(let p of PP){let a=0n;for(let i=0;i<Y.length;i++)a+=val[i]*(p.c[i]/D);G[p.z]=a-mul(Z3,ev(p.f,x))[1];}
return canon.map(i=>G[i]);}
function check(g,ylim=6){let n=[];
for(let t=0;t<K;t++)if(g[t]<0n){let a=[t%13,(t/13|0)%13,t/169|0],out=[];
 for(let x=0;x<=ylim;x++)for(let y=-ylim;y<=ylim;y++)for(let z=-ylim;z<=ylim;z++){if((x===0&&y<0)||(x===0&&y===0&&z<=0))continue;if(a[0]<x||a[0]+x>12||a[1]<Math.abs(y)||a[1]+Math.abs(y)>12||a[2]<Math.abs(z)||a[2]+Math.abs(z)>12)continue;let j=x+13*y+169*z;if(g[t+j]>0n&&g[t-j]>0n)out.push([t+j,t-j]);}
n.push({t,p:out});}
n.sort((a,b)=>a.p.length-b.p.length);
const mn=(a,b)=>a<b?a:b;
for(let a of n){let need=(-g[a.t]+1n)/2n;
 a.p.sort(([x,y],[z,w])=>mn(g[z],g[w])>mn(g[x],g[y])?1:-1);
 for(let [u,v] of a.p){let z=mn(need,mn(g[u],g[v]));g[u]-=z;g[v]-=z;need-=z;if(need===0n)break;}if(need>0n)return false;}
return true;}

const tensor=(arr)=>{for(let j=0;j<3;j++){let nxt=Array(K).fill(0n),q=E[j];for(let i=0;i<K;i++)if(arr[i]){let d=Math.floor(i/q)%13;for(let k=0;k<=d;k++)nxt[i-(d-k)*q]+=arr[i]*BigInt(bw(d,k));}arr=nxt}return arr};
function fasterBound(x){let {Y}=table(x,false);let ar=Array(K).fill(0n);
for(let i=0;i<Y.length;i++){let t=Vp[i].t;ar[t[0]+13*t[1]+169*t[2]]=Y[i].val[0];}
ar=tensor(ar);let G=Array(K).fill(0n);
for(let p of PP) G[p.z]=ar[p.z]-mul(Z3,ev(p.f,x))[1];
return canon.map(i=>G[i]);}

function centered(x){let mid=fd(x[0]+x[1],2n),m=[mid,mid],base=fasterBound(m),{Y}=table(x,true);
let lo=Array(K).fill(0n),hi=Array(K).fill(0n);
for(let i=0;i<Y.length;i++){let t=Vp[i].t,j=t[0]+13*t[1]+169*t[2];[lo[j],hi[j]]=Y[i].derVal}
lo=tensor(lo);hi=tensor(hi);
let G=Array(K).fill(0n),r=x[1]-mid;
for(const p of PP){let rd=mul(Z3,ev(p.f.slice(1).map((x,j)=>x*BigInt(j+1)),x));let a=lo[p.z]-rd[1],b=hi[p.z]-rd[0];
let V=b>-a?b:-a;if(V<0n)V=0n;G[p.z]=base[p.z]-cu(r*V,D);}
return canon.map(i=>G[i]);}

function verify(interval, predicate) {
  const pending=[interval]; let accepted=0,tried=0;
  while(pending.length){const [a,b]=pending.pop();tried++;if(predicate([a,b])){accepted++;continue;}
    const m=fd(a+b,2n);
    if(m===a || tried>15000) throw Error("Unresolved interval");
    pending.push([a,m],[m,b]);
  }
  return {accepted,tried};
}
const local=[0n,D/1024n], cubic=PP.find(p=>p.z===183);
if(cmp(cubic,local,table(local,true),true)<=0n) throw Error("Local cubic derivative");
const p0=verify(local,x=>{const T=table(x,false);return PP.every(p=>p.z===183||cmp(p,x,T)>0n)});
const p1=verify([D/1024n,D],x=>{const T=table(x,false);return PP.every(p=>cmp(p,x,T)>0n)});
const neg=verify([fd(-9n*D,10n),0n],x=>check(centered(x)));
console.log({aligned:[p0,p1],opposed:neg});
const Q=1_000_000n;

function floorSqrt(x){let a=0n,b=1n;while(b*b<=x)b*=2n;while(b-a>1n){const m=(a+b)/2n;if(m*m<=x)a=m;else b=m;}return a}
let checks=0;for(let n=1;n<=4;n++)for(let k=1;k<3*n;k++){let low=0n;for(let j=0;j<=n;j++){let b=bw(n,j),v=(j?BigInt(3*j)*bw(3*j-1,k):0n)+BigInt(3*j-3*n)*bw(3*j+1,k);let r=floorSqrt(b*Q*Q);low+=v*b*(v>=0n?r:r+1n);}if(low<=0n)throw Error('binomial positivity');checks++;}
const lo=100n*Q+84n*floorSqrt(6n*Q*Q)+288n*floorSqrt(3n*Q*Q);
const hi=18n*Q+6n*(floorSqrt(6n*Q*Q)+1n);
if(64n*15n**6n*lo*Q**2n<=16n**6n*hi**3n)throw Error('tetrahedron margin');
console.log({tetrahedronDerivativeChecks:checks});
