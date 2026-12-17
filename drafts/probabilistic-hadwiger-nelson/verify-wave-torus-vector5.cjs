// Rational half-angle grid and exact Taylor enclosures.
"use strict";
function check(){
 const Lnum=923677693607n,Lden=500000000000n,N=8192n,S=10n**18n;
 const modes=[[1n,1n,477n],[5n,1n,150n],[4n,2n,90n],[6n,0n,86n],[9n,1n,53n],[2n,0n,51n],[10n,0n,15n],[2n,4n,8n]];
 const fact=[1n];for(let k=1n;k<=28n;k++)fact.push(fact.at(-1)*k);
 const mass=modes.reduce((s,x)=>s+x[2],0n);
 function cosine(a,b){ // a*pi/b; reduce to [0,pi], then use 355/113.
  a=a%(2n*b);if(a<0n)a=-a;if(a>b)a=2n*b-a;
  const n=a*355n,d=b*113n,nn=n*n,dd=d*d;
  let nl=1n,dl=1n,lo=0n,hi=0n;
  for(let k=0;k<=13;k++){
   const s=S*nl/(dl*fact[2*k]);if(k%2===0){lo+=s;hi+=s+1n;}else{lo-=s+1n;hi-=s;}nl*=nn;dl*=dd;
  }
  hi+=S*nl/(dl*fact[28])+1n;
  return [lo-S/1000000n,hi+S/1000000n];
 }
 const upper=(a,b)=>[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]].reduce((x,y)=>x>y?x:y);
 const lipNumerator=modes.reduce((s,[m,n,w])=>s+w*(110n*m+264n*n),0n); // pi<22/7,L>9/5: denominator 63
 if(lipNumerator>=10n*63n*mass)throw Error("lip");
 let mx=null;for(let j=0n;j<=N;j++){const A=N*N-j*j,B=N*N+j*j,C=2n*j*N;
  let s=0n;for(const [m,n,w] of modes)s+=w*upper(cosine(m*Lden*A,Lnum*B),cosine(4n*n*C,3n*B));
  if(mx===null||s>mx)mx=s;
  if(1000n*s> -252n*mass*S*S)throw Error("grid");
 }
 if(-252n*4n*N+40000n>=-1000n*N)throw Error("between");
 return {samples:(N+1n).toString(),mass:mass.toString(),maxNumerator:mx.toString(),maxDenominator:(mass*S*S).toString(),verified:true};
}
console.log(JSON.stringify(check(), null, 2));
