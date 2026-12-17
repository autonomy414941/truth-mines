"use strict";
const C=[1,4,6,4,1], B=[[1,4,6,4,1],[1,2,0,-2,-1],[1,0,-2,0,1],[1,-2,0,2,-1],[1,-4,6,-4,1]];
const ES=[[1,4,6,4,1],[1,2,0,-2,-1],[1,0,-2,0,1]];
function go(n) {
  const P=ES.map(e=>Array.from({length:5**n},(_,t)=>e.map((c,j)=>{
    for(let i=0;i<n;i++) c*=B[j][Math.floor(t/5**i)%5]; return c;
  })));
const Q=1n<<36n, q=(n)=>BigInt(n)*Q, div=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),ceil=(x,y)=>-div(-x,y);
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=(a)=>[-a[1],-a[0]],mul=(a,b)=>{const t=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [div(t.reduce((a,b)=>a<b?a:b),Q),ceil(t.reduce((a,b)=>a>b?a:b),Q)]};
function sr(x){if(x<=0n)return 0n;let a=0n,b=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(b-a>1n){let m=(a+b)>>1n;if(m*m<=x)a=m;else b=m;}return b*b===x?b:a}
const sqrt=(a)=>[sr(a[0]*Q),sr(a[1]*Q)+1n];
const ev=(p,t)=>p.reduceRight((a,b)=>add(mul(a,t),[q(b),q(b)]),[0n,0n]);
const d=(p)=>p.slice(1).map((a,i)=>a*(i+1));
function panel(M,t,deriv){let s=[0n,0n];for(const p of M){let u=ev(p,t);u=[u[0]<0n?0n:u[0],u[1]];let r=sqrt(u);if(!deriv){s=add(s,mul(u,r));continue}let w=ev(d(p),t),w2=mul(w,w);if(w2[0]<0n)w2[0]=0n;let term=add([div(w2[0]*Q,r[1]),ceil(w2[1]*Q,r[0])],mul([q(2),q(2)],mul(ev(d(d(p)),t),r)));s=add(s,term)}return s;}
let local=[0n,Q/64n],D=[0,1,2].map(k=>panel(P[k],local,true));if (!(D[0][0]>D[1][1] && D[1][0]>D[2][1])) throw Error("local second derivative");
let todo=[[Q/64n,Q]],good=0,bad=0;
while(todo.length){const t=todo.pop(),u=[0,1,2].map(k=>panel(P[k],t,false));if(u[0][0]>u[1][1] && u[1][0]>u[2][1]){good++;continue}
let m=(t[0]+t[1])/2n;if(m===t[0]||good+bad>500000){throw Error("unresolved interval");}bad++;todo.push([t[0],m],[m,t[1]]);
}console.log(`dimension ${n}: ${good} exact intervals and the local second-derivative panel`);
}
for(let n=2;n<=3;n++) go(n);
