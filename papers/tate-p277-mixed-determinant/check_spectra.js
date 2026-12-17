#!/usr/bin/env node
"use strict";
// Exact finite-field and polynomial checks. Peak arrays: about 170 MB.
// Geometric transfer and specialization are not checked by this script.
const p=277, ds=[1,206], alpha=[19n,12n], zeta=[1n,1n];
const M3=49**3%277;
function ck(v,msg){if(!v)throw Error(msg);}
const add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-a,-b];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d];
const conj=([a,b])=>[a-b,-b], scale=([a,b],m)=>[a*m,b*m];
const exp=(a,n)=>n?mul(a,exp(a,n-1)):[1n,0n], Tr=([a,b])=>2n*a-b;
function div(a,b){
  const t=mul(a,conj(b)), [d,z]=mul(b,conj(b));
  ck(!z&&d&&t.every(x=>x%d===0n),"nonintegral division");
  return t.map(x=>x/d);
}
function branchCheck(){
  const mod=x=>(x%p+p)%p, b=145;
  const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
  function R(a,b){
    a=[...a];
    const h=Array.from({length:p},(_,i)=>i).find(i=>mod(i*b.at(-1))===1);
    while(a.length>=b.length){const k=a.length-b.length,c=mod(h*a.at(-1));for(let j=0;j<b.length;j++)a[k+j]=mod(a[k+j]-c*b[j]);trim(a);}
    return a;
  }
  const gcd=(a,b)=>b.length?gcd(b,R(a,b)):a;
  ck(3*49**2%277===1&&M3===201,"family parameters");
  for(const d of ds){
    const f=[4+b+d,8+2*b,5+b,1].map(mod);
    const df=f.slice(1).map((x,j)=>mod((j+1)*x));
    ck(d!==0&&d!==M3&&gcd(f,df).length===1,"branch smoothness");
  }
}
branchCheck();
function counts(n,f){
  const q=p**n,L=q-1,h=q/p,H=p*p;
  const A=(a,b)=>(a%p+b%p)%p+p*((((a/p|0)%p)+((b/p|0)%p))%p)+H*((a/H|0)+(b/H|0))%q;
  const M=(a,b)=>a%p*b%p+p*(((a/p|0)%p*b)%p)+H*((a/H|0)*b%p);
  const F=M(f,p-1),step=a=>A((a%h)*p,M(F,a/h|0));
  const log=new Int32Array(q);log.fill(-1);
  const e=new Int32Array(L);
  let z=1;for(let i=0;i<L;i++,z=step(z)){
    ck(z!==0&&log[z]===-1,"not a primitive presentation");e[i]=z;log[z]=i;
  }
  ck(z===1,"primitive cycle");
  // Exhaustion of the nonzero elements by one multiplicative cycle certifies
  // that the indicated quotient ring is a field.
  const chi=a=>a?((log[a]&1)?-1:1):0;
  let tr0=0,tr1=0;
  for(let x=0;x<q;x++){
    const y=x?e[3*log[x]%L]:0;tr0-=chi(A(y,1));tr1-=chi(A(y,e[1]));
  }
  const T=ds.map(()=>Array(6).fill(0));
  for(let s=1;s<q;s++){
    const k=chi(A(s,p-1));if(!k)continue;const l=log[s],a=M(e[(4*l+log[M3])%L],p-1);
    for(let j=0;j<ds.length;j++){
      const b=A(ds[j],a);if(b)T[j][(2*l+log[b])%6]-=k;
    }
  }
  const an=exp(alpha,n);
  ck(Tr(an)===BigInt(tr0),"base elliptic trace");
  const z1=Tr(mul(an,zeta))===BigInt(tr1)?zeta:conj(zeta);
  ck(Tr(mul(an,z1))===BigInt(tr1),"sextic twist orientation");
  return T.map(row=>mul(an,row.reduce((a,b,k)=>add(a,scale(exp(z1,k),BigInt(b))),[0n,0n])));
}
const S=[counts(1,5),counts(2,288),counts(3,295)];
const wanted=[["1","-329","154843","-22097952","5270975384","223718898758","404436670238936","-130098144374924832","69947176977244742227","-11403391913179329326249","2659485890900719634874649"],["1","-277","-17451","27622440","-3443137146","-953748989442","-264188470075434","162622680468656040","-7883134435718101539","-9601032097114511317237","2659485890900719634874649"]];
const quintics=ds.map((d,k)=>{
  const a=[[1n,0n]];
  for(let n=1;n<=3;n++)
    a[n]=div(neg(S.slice(0,n).reduce((r,s,i)=>add(r,mul(s[k],a[n-i-1])),[0n,0n])),[BigInt(n),0n]);
  a[5]=div(scale(a[3],277n**4n),conj(a[2]));
  a[4]=div(mul(a[5],conj(a[1])),[277n**2n,0n]);
  const det=mul(exp(zeta,k?1:5),mul(exp(alpha,6),exp(conj(alpha),4)));
  ck(det.every((x,j)=>x===a[5][j]),"determinant identity");
  const f=Array.from({length:11},(_,i)=>a.reduce((r,b,j)=>a[i-j]?add(r,mul(b,conj(a[i-j]))):r,[0n,0n]));
  ck(f.every(([x,y],j)=>!y&&String(x)===wanted[k][j]),"rational polynomial");
  const val=x=>{let n=0;while(x%277n===0n){n++;x/=277n;}return n;};
  const v=f.map(([x])=>val(x)),h=[];
  for(let j=0;j<v.length;j++){
    while(h.length>=2){
      const r=h.at(-2),s=h.at(-1);
      if((v[s]-v[r])*(j-s)<(v[j]-v[s])*(s-r))break;h.pop();
    }
    h.push(j);
  }
  ck(h.join() === (k?"0,2,8,10":"0,1,9,10"),"Newton polygon");
  ck(h.slice(1).map((j,i)=>(v[j]-v[h[i]])/(j-h[i])).join() === (k?"0.5,1,1.5":"0,1,2"),"slopes");
  console.log(d, S.map(row=>String(Tr(row[k]))).join(","), wanted[k].join(","));
  return a;
});
function type(a,p){
  const mod=x=>(x%p+p)%p, trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
  const pw=(x,n)=>{let r=1;while(n){if(n&1)r=mod(r*x);x=mod(x*x);n>>=1;}return r;};
  const P=(u,v)=>{let q=Array(u.length+v.length-1).fill(0);for(let i=0;i<u.length;i++)for(let j=0;j<v.length;j++)q[i+j]=mod(q[i+j]+u[i]*v[j]);return trim(q);};
  function R(a,b){a=[...a];while(a.length>=b.length){const k=a.length-b.length,c=mod(a.at(-1)*pw(b.at(-1),p-2));for(let j=0;j<b.length;j++)a[k+j]=mod(a[k+j]-c*b[j]);trim(a);}return a;}
  const gcd=(a,b)=>b.length?gcd(b,R(a,b)):a;
  const w=Array.from({length:p},(_,x)=>x).find(x=>mod(x*x+x+1)===0);
  ck(w!==undefined,"CM prime not split");
  const f=a.map(([x,y])=>Number((x+BigInt(w)*y)%BigInt(p))).reverse().map(mod);
  ck(gcd(f,trim(f.slice(1).map((x,i)=>mod(x*(i+1))))).length===1,"ramification");
  let g=[0,1];const ds=[],hits=[];
  for(let n=1;n<=5;n++){
    let d=p,z=[1],u=g;
    while(d){if(d&1)z=R(P(z,u),f);u=R(P(u,u),f);d>>=1;}g=z;
    const r=g.slice();while(r.length<2)r.push(0);r[1]=mod(r[1]-1);
    const l=gcd(f,trim(r)).length-1;
    const h=(l-ds.reduce((a,x,i)=>n%(i+1)?a:a+x*(i+1),0))/n;
    ck(Number.isInteger(h)&&h>=0,"factor counts");
    ds.push(h);for(let k=0;k<h;k++)hits.push(n);
  }return hits.join();
}
ck(type(quintics[0],7)==="2,3"&&type(quintics[1],7)==="5","distinct splitting fields");
ck(type(quintics[0],37)==="1,1,1,2"&&type(quintics[0],67)==="5","first S5");
ck(type(quintics[1],223)==="2,3","second S5");
console.log("All arithmetic checks passed.");
