
const buf=new ArrayBuffer(8), F=new Float64Array(buf), U=new Uint32Array(buf);
F[0]=1;if(U[0]!==0||U[1]!==0x3ff00000)throw Error('little-endian IEEE binary64 required');
function next(x,plus){
 if(!Number.isFinite(x))throw Error('nonfinite next');
 if(x===0)return plus?Number.MIN_VALUE:-Number.MIN_VALUE;
 F[0]=x; if((x>0)===plus){if(U[0]===4294967295){U[0]=0;U[1]++}else U[0]++;}
 else {if(U[0]===0){U[0]=4294967295;U[1]--}else U[0]--;}
 return F[0];
}
const dn=x=>next(x,false), up=x=>next(x,true), one=[1,1], zero=[0,0];
const has=a=>a[0]<=0&&a[1]>=0, N=a=>[-a[1],-a[0]];
const dv=new DataView(new ArrayBuffer(8));
function bits(x){dv.setFloat64(0,x);let f=dv.getBigUint64(0),e=Number((f>>52n)&2047n);return [(f>>63n?-1n:1n)*((f&((1n<<52n)-1n))+(e?1n<<52n:0n)),e?e-1075:-1074];}
function add(a,b){const e=Math.min(a[1],b[1]);return [(a[0]<<BigInt(a[1]-e))+(b[0]<<BigInt(b[1]-e)),e];}
function mul(a,b){return [a[0]*b[0],a[1]+b[1]];}
function cmp(a,b){return add(a,[-b[0],b[1]])[0];}
function verify(x,q,u){const h=cmp(bits(x),q);if(u?h<0n:h>0n)throw Error('nonenclosure');return x;}
const sum=(a,b,u)=>verify((u?up:dn)(a+b),add(bits(a),bits(b)),u);
const prod=(a,b,u)=>verify((u?up:dn)(a*b),mul(bits(a),bits(b)),u);
const A=(a,b)=>[sum(a[0],b[0],false),sum(a[1],b[1],true)],S=(a,b)=>A(a,N(b));
function M(a,b){const x=a.flatMap(v=>b.map(w=>[v,w]));return [Math.min(...x.map(([v,w])=>prod(v,w,false))),Math.max(...x.map(([v,w])=>prod(v,w,true)))];}
function Q(a){if(has(a))return [0,Math.max(...a.map(x=>prod(x,x,true)))];return [Math.min(...a.map(x=>prod(x,x,false))),Math.max(...a.map(x=>prod(x,x,true)))];}
function recip(x,u){const r=(u?up:dn)(1/x),h=cmp(mul(bits(r),bits(x)),bits(1))*(x<0?-1n:1n);if(u?h<0n:h>0n)throw Error('reciprocal nonenclosure');return r;}
function D(a,b){if(has(b))throw Error('zero denominator');return M(a,[recip(b[1],false),recip(b[0],true)]);}
function rt(a){
 if(a[0]<0)throw Error('sqrt negative');
 let t=Math.sqrt(a[0]),u=Math.sqrt(a[1]);
 while(t>0&&Q([t,t])[1]>a[0])t=dn(t);
 while(u>0&&Q([u,u])[0]<a[1])u=up(u);
 return [t,u];
}
function cb(a){
 let t=Math.cbrt(a[0]),u=Math.cbrt(a[1]);
 while(M(Q([t,t]),[t,t])[1]>a[0])t=dn(t);
 while(M(Q([u,u]),[u,u])[0]<a[1])u=up(u);
 return [t,u];
}
const ca=(a,b)=>[A(a[0],b[0]),A(a[1],b[1])], cn=a=>[N(a[0]),N(a[1])];
const cs=(a,b)=>ca(a,cn(b)), cm=(a,b)=>[S(M(a[0],b[0]),M(a[1],b[1])),A(M(a[0],b[1]),M(a[1],b[0]))];
const cq=a=>[S(Q(a[0]),Q(a[1])),M([2,2],M(a[0],a[1]))];
function cd(a,b){const e=A(Q(b[0]),Q(b[1]));if(e[0]<=0)return null;const c=cm(a,[b[0],N(b[1])]);return [D(c[0],e),D(c[1],e)];}
const pairs=[[0,1],[0,2],[1,2]], sigs=[[1,1],[1,-1],[-1,1],[-1,-1]];
const unit=[one,zero];
const cconj=a=>[a[0],N(a[1])];
const cscale=(a,b)=>[M(a[0],b),M(a[1],b)];
const abs2=a=>A(Q(a[0]),Q(a[1]));
function rad(a){return rt([Math.max(a[0],0),a[1]])}
const na=(a,b)=>[a[0]+b[0],a[1]+b[1]], ns=(a,b)=>[a[0]-b[0],a[1]-b[1]], nm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const nd=(a,b)=>{const w=b[0]*b[0]+b[1]*b[1];return [(a[0]*b[0]+a[1]*b[1])/w,(a[1]*b[0]-a[0]*b[1])/w]};
const nabs=a=>Math.hypot(...a), mid=a=>a.map(x=>(x[0]+x[1])/2), normhi=a=>up(Math.max(Math.abs(a[0][0]),Math.abs(a[0][1]))+Math.max(Math.abs(a[1][0]),Math.abs(a[1][1])));
const abslo=a=>!has(a)?Math.min(Math.abs(a[0]),Math.abs(a[1])):0;
const normlo=a=>Math.max(abslo(a[0]),abslo(a[1]));
const point=a=>[[a[0],a[0]],[a[1],a[1]]];
const cc=a=>[[a,a],zero];
function coef(T,a,b){
 const T2=cq(T),T3=cm(T2,T),T4=cq(T2);
 const A0=cm(ca(unit,T2),T3), B0=cscale(cq(cs(unit,T2)),[a,a]), C0=cscale(cm(cq(cs(unit,T2)),T3),[b,b]);
 const D0=cscale(T2,[2,2]);
 let P=Array.from({length:10},()=>[zero,zero]);
 const L=[T4,cn(ca(cscale(T4,[2,2]),D0)),ca(ca(T4,cscale(T2,[4,4])),unit),cn(ca(cc(2),D0)),unit];
 for(let i=0;i<5;i++)P[2*i]=cm(A0,L[i]);
 const B=[T4,cs(T4,D0),cs(unit,D0),unit];
 const C=[T2,cs(unit,D0),cs(T2,cc(2)),unit];
 for(let i=0;i<4;i++)P[2*i+3]=ca(cm(B0,B[i]),cm(C0,C[i]));
 return P;
}
const bin=Array.from({length:10},(_,i)=>Array.from({length:10},(_,j)=>j>i?0:(()=>{let n=1;for(let k=1;k<=j;k++)n=n*(i+1-k)/k;return n;})()));
function shifted(P,c){
 let L=[P[P.length-1]],C=point(c);
 for(let i=P.length-2;i>=0;i--){
  let M=[ca(cm(L[0],C),P[i])];
  for(let k=1;k<L.length;k++)M.push(ca(cm(L[k],C),L[k-1]));
  M.push(L[L.length-1]);L=M;
 }
 return L;
}
function certify(L,R,m=1){
 let power=bits(1),left=bits(0),right=bits(0);
 for(let j=0;j<L.length;j++){
  const q=L[j];
  if(j===m)left=mul(bits(Math.max(...q.map(x=>has(x)?0:Math.min(...x.map(Math.abs))))),power);
  else right=add(right,mul(add(bits(Math.max(...q[0].map(Math.abs))),bits(Math.max(...q[1].map(Math.abs)))),power));
  power=mul(power,bits(R));
 }
 return cmp(left,right)>0n;
}
const rect=(c,r)=>c.map(a=>[sum(a,-r,false),sum(a,r,true)]);
const n2=a=>A(Q(a[0]),Q(a[1]));
const Cconj=a=>[a[0],N(a[1])];
const csca=(a,b)=>[M(a[0],b),M(a[1],b)];
function test(T,U,P){
 if(n2(U)[0]>1)return 1;
 let v=[zero,zero];for(let i=P.length-1;i>=0;i--)v=ca(cm(v,U),P[i]);
 if(!has(v[0])||!has(v[1]))return 2;
 const vv=cd(unit,cq(T)),ww=cd(unit,cq(U)); if(vv===null||ww===null)return 0;
 if(vv[0][0]>=0&&ww[0][0]>=0)return 3;
 const D=cm(vv,Cconj(ww))[1],B=[D,ww[1],N(vv[1])];
 if(B.some(a=>a[0]>0)&&B.some(a=>a[1]<0))return 3;
 const t=[unit,T,U],q=t.map((a,i)=>csca(a,B[i]));
 let all=true;
 for(let j=0;j<3;j++){
  const a=q[(j+1)%3],b=q[(j+2)%3];
  for(const c of [b,cn(b)])if(has(S(n2(ca(a,c)),n2(q[j]))))all=false;
 }
 if(all)return 4;
 let E=[zero,zero];
 for(let j=0;j<3;j++){
  const [a,b]=pairs[j],g=cd(cm(t[a],t[b]),cs(cq(t[b]),cq(t[a])));
  if(g===null)return 0;
  E=ca(E,csca(g,M(M(B[a],B[b]),[j===1?-1:1,j===1?-1:1])));
 }
 if(!has(E[0]))return 5;
 return 0;
}
const Sreal=S;
const [fc,centres,data,pzero]=JSON.parse(require('fs').readFileSync(0,'utf8'));
const dr=1e-9, DP=fc.slice().reverse().map(cc);
// The inward transfer square in the positive-side replay is contained
// in one of the closed local squares checked in this replay.
if(!centres.some(a=>up(Math.abs(a[0]-2.5133297003467554))<1e-10
 &&up(Math.abs(a[1]-1.5277432951180427))<1e-10))
 throw Error('missing positive-side local transfer centre');
if(!centres.some(a=>up(Math.abs(a[0]-2.882219503534653))<1e-10
 &&up(Math.abs(a[1]))<1e-10))
 throw Error('missing positive-collar local transfer centre');
if(!centres.some(a=>up(Math.abs(a[0]-1.3431108749033638))<1e-10
 &&up(Math.abs(a[1]-1.4739544993991458))<1e-10))
 throw Error('missing central local transfer centre');
if(!centres.some(a=>a[0]>-.42&&a[0]<-.4&&up(Math.abs(a[0]+.41157521996981505))<1e-10
 &&up(Math.abs(a[1]))<1e-10))
 throw Error('missing negative-join branch transfer centre');
function cover(P,seeds,first=1e-10){
 let ans=[];
 for(const [x,y,m] of seeds){
  const c=[x,y],L=shifted(P,c);let R=first;
  while(R<.2&&!certify(L,R,m))R*=2;
  if(R>=.2)throw Error('no disk '+[x,y,m]);
  for(const [a,ar] of ans)if(normlo(cs(point(c),point(a)))<=sum(R,ar,true))throw Error('overlap');
  ans.push([c,R]);
 }
 return ans;
}
function quotientPoly(d){
 const u=cq(d),v=cm(u,d),w=cq(u);
 return [ca(cs(v,cscale(u,[7,7])),cscale(d,[12,12])),
   cs(ca(ca(cscale(w,[-2,-2]),cscale(v,[14,14])),ca(cscale(u,[-13,-13]),cscale(d,[-35,-35]))),cc(2)),
   ca(cscale(v,[-23,-23]),ca(cscale(u,[71,71]),cscale(d,[42,42]))),
   cm(cscale(d,[-9,-9]),ca(cscale(d,[7,7]),cc(3)))];
}
function phaseTest(t){
 const q=t.map(n2), min=Math.min(...q.map(a=>a[1])),max=Math.max(...q.map(a=>a[0]));
 if(cmp(mul(bits(min),bits(100000)),bits(max))<0n)return 1;
 const w=t.map(z=>cd(unit,cq(z)));if(w.some(x=>x===null))return 0;
 if(w.every(x=>x[0][0]>0)||w.every(x=>x[0][1]<0))return 2;
 const B=w.map((x,i)=>cm(w[(i+1)%3],Cconj(w[(i+2)%3]))[1]);
 if(B.some(a=>a[0]>0)&&B.some(a=>a[1]<0))return 2;
 let all=true;const S=t.map((x,i)=>csca(x,B[i]));
 for(let i=0;i<3;i++){
  const a=S[(i+1)%3],b=S[(i+2)%3];
  for(const c of [b,cn(b)])if(has(Sreal(n2(ca(a,c)),n2(S[i]))))all=false;
 }
 return all?3:0;
}
function evalQ(d,k,ts){
 const q=cm(d,k),r=cm(q,k);
 const p=[cn(r),q,cc(-1),unit];
 if(ts.reduce((a,b)=>a+b[2],0)!==3)throw Error('third-level count');
 const t=cover(p,ts).flatMap(([a,b],i)=>Array(ts[i][2]).fill(rect(a,b)));
 return phaseTest(t);
}
const dq=cover(DP,centres.map(a=>[...a,1]));
if(dq.length!==7||dq.some(a=>a[1]>dr))throw Error('degree seven disks');
const stats=[0,0,0,0];
for(let j=0;j<11;j++){
 const d=j<7?rect(dq[j][0],dq[j][0][0]<-.4 && dq[j][0][0]>-.42 ? 2e-8 : dr):j===7?rect([3,0],dr):j===8?rect([-1,0],dr):j===9?[A(D([-3,-3],[7,7]),[-1.4e-8,1.4e-8]),[-1.4e-8,1.4e-8]]:rect([4,0],dr);
 const p=quotientPoly(d),row=data[j];
 const count=row.reduce((a,b)=>a+b[2],0);
 if(count!==(j===9?2:3))throw Error('second-level incomplete');
 const ks=cover(p,row.map(a=>a.slice(0,3)));
 if(j===9){
  const rr=2.5e-7;
  if(!certify(shifted(p.slice().reverse(),[0,0]),rr))throw Error('infinity root');
  for(const [c,r] of ks){
   const Z=cs(unit,cm(rect(c,r),rect([0,0],rr)));
   if(Z.every(has))throw Error('reciprocal overlap');
  }
 }
 for(let m=0;m<row.length;m++){
  const [v,r]=ks[m],f=evalQ(d,rect(v,r),row[m][3]);
  if(!f)throw Error('unresolved quotient cluster '+[j,m,v,r]);
  stats[f]++;
 }
}
console.log('quotient degenerate charts',stats);
for(const [i,t] of pzero.entries()){
 const s3=i===0?D(rt([2,2]),[3,3]):D(one,rt([7,7])), dr0=[-1e-7,1e-7];
 const p=[[dr0,N(A(s3,dr0))],unit,[dr0,dr0],unit];
 const disks=cover(p,t.map(a=>[...a,1]),.001);
 if(disks.some(([a,r])=>cd(unit,cq(rect(a,r)))[0][1]>=0))throw Error('zero sum chart');
}
const mr=[-1e-9,1e-9], third=1/3;
const r0=rect([-2/27,0],1e-9);
const t0=[third,third+1/Math.sqrt(3),third-1/Math.sqrt(3)];
const disks0=cover([cn(r0),[mr,mr],cc(-1),unit],t0.map(a=>[a,0,1]),.001);
if(disks0.some(([a,r])=>cd(unit,cq(rect(a,r)))[0][0]<=0))throw Error('zero pair sum chart');
console.log('the invariant axis cubic boxes are incompatible with a positive moment');
