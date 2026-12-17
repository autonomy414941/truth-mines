'use strict';
const mode=process.argv[2];
if(mode!==undefined && mode!=='flattening')throw Error('usage: node verify_signed_comparison_15.js [flattening]');
const coeffTwice=mode==='flattening'?4n:1n;
const S=2n**224n,H=16000,J=BigInt(H),half=28*H;
function fl(a,b){return a>=0n?a/b:-((-a+b-1n)/b);}
const ce=(a,b)=>-fl(-a,b), r=(a,b)=>[fl(S*a,b),ce(S*a,b)];
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]];
function mul(x,y){const v=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];return [fl(v.reduce((a,b)=>a<b?a:b),S),ce(v.reduce((a,b)=>a>b?a:b),S)];}
const sc=(x,a,b)=>mul(x,r(a,b));
function isqrt(a){if(a===0n)return 0n;let x=1n<<BigInt(Math.ceil(a.toString(2).length/2));for(;;){const y=(x+a/x)/2n;if(y>=x)return x;x=y;}}
function sqrt(x){if(x[0]<0n)throw Error('sqrt');return [isqrt(x[0]*S),isqrt(x[1]*S)+1n];}
function expPt(x){if(x<0n)throw Error('negative exp input');if(x===0n)return [S,S];if(x>=150n*S)return [0n,S>>200n];
 let a=1n,b=1n,L=S,U=S,lo=0n;
 for(let j=1n;j<=22n;j++){a*=-x;b*=1024n*S*j;L+=fl(S*a,b);U+=ce(S*a,b);if(j===21n)lo=L;}
 let v=[lo,U];for(let j=0;j<10;j++)v=mul(v,v);return v;
}
const expI=x=>[expPt(x[1])[0],expPt(x[0])[1]];
const [sl,su]=sqrt(r(2n,3n)), a=[S-su,S-sl];
const K=sc(a,243n,64n), D=sc(add(sc(a,11n,6n),r(-1n,3n)),81n,32n);
// e^{-K (j/H)^2}. Each next ratio is obtained from the preceding
// one by multiplication by the constant e^{-2K/H^2}.
const max=15*H, v=[S], w=[S], delta=expI(sc(K,2n,J*J));
let gap=expI(sc(K,1n,J*J));
for(let j=1;j<=max;j++){
 v.push(v[j-1]*gap[0]/S);w.push(ce(w[j-1]*gap[1],S));
 gap=[gap[0]*delta[0]/S,ce(gap[1]*delta[1],S)];
}
if(K[0]*225n<=150n*S)throw Error('far tail exponent');
const weight=Array.from({length:37},(_,i)=>expI(sc(D,BigInt(324-(i-18)**2),1n)));
let p=[106414597n,192435468n,200178911n,61627n,909397n],
    q=mode==='flattening'?[1400000n,-8700000n,26000000n,-49600000n,67300000n]:[3242515n,-15040420n,35677061n,-57827991n,71738014n];
p=[...p,...p.slice().reverse()];q=[...q,...q.slice().reverse().map(x=>-x)];
if(p.reduce((a,b)=>a+b)!==10n**9n || p.some((x,i)=> 10000n*x < 10n*(q[i]<0n?-q[i]:q[i])))throw Error('coefficient bound');
function conv(a,b){const c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c;}
const p2=conv(p,p), P=conv(p2,p2), C=conv(p2,conv(p,q)), E=conv(p2,conv(q,q));
const coeff=(X,d)=>X.map((x,i)=>sc(weight[i],x,10n**BigInt(d)));
const pc=coeff(P,36), cc=coeff(C,35), ec=coeff(E,34);
let upper=0n,lower=0n;
for(let j=0;j<half;j++){
 let pl=0n,ph=0n,cl=0n,ch=0n,el=0n,eh=0n;
 for(let s=-18;s<=18;s++){
  const x=Math.abs(j-s*H),y=Math.abs(j+1-s*H),maxd=Math.max(x,y),mind=Math.min(x,y),i=s+18,
       lo=maxd<=max?v[maxd]:0n, hi=mind<=max?w[mind]:S>>200n;
  pl+=pc[i][0]*lo;ph+=pc[i][1]*hi;
  cl+=cc[i][0]*(cc[i][0]>=0n?lo:hi);ch+=cc[i][1]*(cc[i][1]<=0n?lo:hi);
  el+=ec[i][0]*(ec[i][0]>=0n?lo:hi);eh+=ec[i][1]*(ec[i][1]<=0n?lo:hi);
 }
 const [a,b]=sqrt([fl(pl,S),ce(ph,S)]);
 if(a<=0n)throw Error('nonpositive central integrand denominator');
 cl=fl(cl,S);ch=ce(ch,S);el=fl(el,S);eh=ce(eh,S);
 const cmax=cl*cl>ch*ch?cl*cl:ch*ch,
       cmin=cl<=0n&&ch>=0n?0n:cl*cl<ch*ch?cl*cl:ch*ch;
 upper+=ce(coeffTwice*cmax,2n*a)+ce(eh*(eh>=0n?b:a),S);
 lower+=fl(coeffTwice*cmin,2n*b)+fl(el*(el>=0n?a:b),S);
}
if(K[0]<S/2n)throw Error('tail curvature');
const tail=ce(S,10n**20n), hi=ce(upper*2n,J)+tail, lo=fl(lower*2n,J)-tail;
if(hi>=0n)throw Error('no certified negative sign '+Number(hi)/Number(S));
console.log({lo:Number(lo)/Number(S),hi:Number(hi)/Number(S),boxes:half});

