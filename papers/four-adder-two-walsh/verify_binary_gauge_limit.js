'use strict';
// Exact fixed-point interval certificate. All sign decisions use BigInt.
// Floating conversions only display the outward interval (rounded for display).
// Each arity is separate to keep its quadrature constants auditable.
function certifyThree(){
const S=2n**128n, J=22n, H=200n, N=28;
function floor(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
function ceil(a,b){return -floor(-a,b)}
const rat=(a,b)=>[floor(S*a,b),ceil(S*a,b)];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
function mul(a,b){let v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];let l=v.reduce((x,y)=>x<y?x:y),u=v.reduce((x,y)=>x>y?x:y);return [floor(l,S),ceil(u,S)]}
function expm(a,b){
 if(a===0n)return [S,S]; if(a>=80n*b)return [0n,S>>80n]; b*=1024n;
 let A=1n,B=1n,lo=S,hi=S;
 for(let j=1n;j<=18n;j++){
  A*=-a;B*=b*j;lo+=floor(S*A,B);hi+=ceil(S*A,B);
  if(j===17n){var bot=lo;}
 }
 let int=[bot,hi]; for(let j=0;j<10;j++)int=mul(int,int);return int;
}
function atanh(a,b){
 let x=a,y=b,aa=a*a,bb=b*b,lo=0n,hi=0n;
 for(let j=0n;j<J;j++){let num=2n*S*x,den=(2n*j+1n)*y;lo+=floor(num,den);hi+=ceil(num,den);x*=aa;y*=bb;}
 return [lo,hi+ceil(3n*S,3n**(2n*J+1n))];
}
const Ln2=atanh(1n,3n);
function logpoint(x){if(x<=0n)throw Error('nonpositive');let m=BigInt(x.toString(2).length-129),a=x,b=S;if(m>=0)b<<=m;else a<<=-m;
 return add(atanh(a-b,a+b),mul([m*S,m*S],Ln2));}
function logi(x){return [logpoint(x[0])[0],logpoint(x[1])[1]]}
const ln3=logi(rat(3n,1n));
const p=[7405683n,89786845n,199320923n,203486545n,4n],v=[4229204n,-16392821n,35636268n,-57241398n,71880929n];p.push(...p.slice().reverse());v.push(...v.slice().reverse().map(x=>-x));
function conv(a,b){let c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c}
const P=conv(conv(p,p),p),C=conv(conv(v,p),p),E=conv(conv(v,v),p),pden=10n**27n,kden=10n**52n;
const groups=Array.from({length:2*N-1},()=>[0n,0n]);let score=[0n,0n], ep=Array.from({length:N},(_,i)=>expm(8n*BigInt(i*i),5n));
for(let i=0;i<N;i++)for(let j=0;j<N;j++){
 let x=mul(rat(C[i]*C[j]+P[i]*E[j],kden),ep[Math.abs(i-j)]);
 groups[i+j]=add(groups[i+j],x);
 score=add(score,mul(x,rat(BigInt((2*i-27)**2+(2*j-27)**2),4n)));
}
score=mul(score,mul(rat(-8n,5n),ln3));
let groupAbs=groups.reduce((s,x)=>s+(x[1]>-x[0]?x[1]:-x[0]),0n);
const gauss=[];
let I=[0n,0n];
for(let i=-800;i<=800;i++){let si=i===-800||i===800?1n:i%2===0?2n:4n;
 let w=mul(expm(5n*BigInt(i*i),2n*H*H),rat(si,3n*H));gauss.push(w);I=add(I,w);}
let logcache=new Map(); const gg=5n*H;
function fn(x){
 if(logcache.has(x))return logcache.get(x);
 let ns=P.map((_,i)=>BigInt(2*i-27)*2n*BigInt(x)*5n-4n*BigInt((2*i-27)**2)*H);
 let m=ns.reduce((a,b)=>a>b?a:b),num=0n,hi=0n;
 for(let j=0;j<N;j++){let w=expm(m-ns[j],gg);num+=P[j]*w[0];hi+=P[j]*w[1];}
 let val=add(rat(m,gg),logi([floor(num,pden),ceil(hi,pden)]));logcache.set(x,val);return val;
}
let ans=mul(score,I);
for(let u=0;u<groups.length;u++){
 let x=[0n,0n],mu=160*(u-27);
 for(let i=-800;i<=800;i++)x=add(x,mul(gauss[i+800],fn(mu+i)));
 ans=add(ans,mul(groups[u],x));
}
const quad=ceil(S*8n*50000000n,180n*H**4n)+ceil(S,10n**8n);
const quadG=ceil(S*8n*1500n,180n*H**4n)+ceil(S,10n**12n);
const scoreAbs=score[1]>-score[0]?score[1]:-score[0];
let err=ceil(groupAbs*quad+scoreAbs*quadG,S);
if(ans[0]-err<=0n)throw Error('not positive '+String(Number(ans[0]-err)/Number(S)));
console.log(JSON.stringify({lo:Number(ans[0]-err)/Number(S),hi:Number(ans[1]+err)/Number(S),score:score.map(x=>Number(x)/Number(S)),abs:Number(groupAbs)/Number(S),num:logcache.size}));
}
function certifyFour(){
const S=2n**128n, J=22n, H=420n, N=37;
function floor(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
function ceil(a,b){return -floor(-a,b)}
const rat=(a,b)=>[floor(S*a,b),ceil(S*a,b)];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
function mul(a,b){let v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];let l=v.reduce((x,y)=>x<y?x:y),u=v.reduce((x,y)=>x>y?x:y);return [floor(l,S),ceil(u,S)]}
function expm(a,b){
 if(a===0n)return [S,S]; if(a>=80n*b)return [0n,S>>80n]; b*=1024n;
 let A=1n,B=1n,lo=S,hi=S;
 for(let j=1n;j<=18n;j++){
  A*=-a;B*=b*j;lo+=floor(S*A,B);hi+=ceil(S*A,B);
  if(j===17n){var bot=lo;}
 }
 let int=[bot,hi]; for(let j=0;j<10;j++)int=mul(int,int);return int;
}
function atanh(a,b){
 let x=a,y=b,aa=a*a,bb=b*b,lo=0n,hi=0n;
 for(let j=0n;j<J;j++){let num=2n*S*x,den=(2n*j+1n)*y;lo+=floor(num,den);hi+=ceil(num,den);x*=aa;y*=bb;}
 return [lo,hi+ceil(3n*S,3n**(2n*J+1n))];
}
const Ln2=atanh(1n,3n);
function logpoint(x){if(x<=0n)throw Error('nonpositive');let m=BigInt(x.toString(2).length-129),a=x,b=S;if(m>=0)b<<=m;else a<<=-m;
 return add(atanh(a-b,a+b),mul([m*S,m*S],Ln2));}
function logi(x){return [logpoint(x[0])[0],logpoint(x[1])[1]]}
const ln3=logi(rat(3n,1n));
const p=[106414597n,192435468n,200178911n,61627n,909397n],v=[3242515n,-15040420n,35677061n,-57827991n,71738014n];p.push(...p.slice().reverse());v.push(...v.slice().reverse().map(x=>-x));
function conv(a,b){let c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c}
const P=conv(conv(p,p),conv(p,p)),C=conv(conv(v,p),conv(p,p)),E=conv(conv(v,v),conv(p,p)),pden=10n**36n,kden=10n**70n;
const groups=Array.from({length:2*N-1},()=>[0n,0n]);let score=[0n,0n], ep=Array.from({length:N},(_,i)=>expm(25n*BigInt(i*i),14n));
for(let i=0;i<N;i++)for(let j=0;j<N;j++){
 let x=mul(rat(C[i]*C[j]+P[i]*E[j],kden),ep[Math.abs(i-j)]);
 groups[i+j]=add(groups[i+j],x);
 score=add(score,mul(x,rat(BigInt((i-18)**2+(j-18)**2),1n)));
}
score=mul(score,add(mul(rat(5n,7n),Ln2),mul(rat(-15n,7n),ln3)));
let groupAbs=groups.reduce((s,x)=>s+(x[1]>-x[0]?x[1]:-x[0]),0n);
const gauss=[];
let I=[0n,0n];
for(let i=-1680;i<=1680;i++){let si=i===-1680||i===1680?1n:i%2===0?2n:4n;
 let w=mul(expm(7n*BigInt(i*i),2n*H*H),rat(si,3n*H));gauss.push(w);I=add(I,w);}
let logcache=new Map(); const gg=7n*H;
function fn(x){
 if(logcache.has(x))return logcache.get(x);
 let ns=P.map((_,i)=>35n*BigInt(i-18)*BigInt(x)-25n*BigInt((i-18)**2)*H);
 let m=ns.reduce((a,b)=>a>b?a:b),num=0n,hi=0n;
 for(let j=0;j<N;j++){let w=expm(m-ns[j],gg);num+=P[j]*w[0];hi+=P[j]*w[1];}
 let val=add(rat(m,gg),logi([floor(num,pden),ceil(hi,pden)]));logcache.set(x,val);return val;
}
let ans=mul(score,I);
for(let u=0;u<groups.length;u++){
 let x=[0n,0n],mu=300*(u-36);
 for(let i=-1680;i<=1680;i++)x=add(x,mul(gauss[i+1680],fn(mu+i)));
 ans=add(ans,mul(groups[u],x));
}
const quad=ceil(S*8n*350000000n,180n*H**4n)+ceil(S,10n**8n);
const quadG=ceil(S*8n*5000n,180n*H**4n)+ceil(S,10n**12n);
const scoreAbs=score[1]>-score[0]?score[1]:-score[0];
let err=ceil(groupAbs*quad+scoreAbs*quadG,S);
if(ans[0]-err<=0n)throw Error('not positive '+String(Number(ans[0]-err)/Number(S)));
console.log(JSON.stringify({lo:Number(ans[0]-err)/Number(S),hi:Number(ans[1]+err)/Number(S),score:score.map(x=>Number(x)/Number(S)),abs:Number(groupAbs)/Number(S),num:logcache.size}));
}
const arity=process.argv[2];
if(arity==='3')certifyThree();
else if(arity==='4')certifyFour();
else throw Error('usage: node verify_binary_gauge_limit.js 3|4');
