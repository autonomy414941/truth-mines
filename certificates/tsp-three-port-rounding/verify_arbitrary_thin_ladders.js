// Verify exact Hall arithmetic for arbitrary thin wiring and constrained thick permutations.
// Computations use bounded integers and exact dyadic midpoints; no floating LP is used.
'use strict';
{

function flow(m,e,demand){
 let n=e.length+m+2,z=n-1,E=Array.from({length:n},()=>[]);
 function add(u,v,c){E[u].push([v,c,E[v].length]);E[v].push([u,0,E[u].length-1]);}
 let req=demand*m; e.forEach(([P,w],i)=>{add(0,1+i,w);for(let x of P)add(1+i,1+e.length+x,req)});
 for(let i=0;i<m;i++)add(1+e.length+i,z,demand);
 let sent=0;
 while(1){let l=Array(n).fill(-1),L=[0];l[0]=0;for(let u of L)for(let [v,c] of E[u])if(c&&l[v]<0){l[v]=l[u]+1;L.push(v)}if(l[z]<0)break;
 let it=Array(n).fill(0);function F(u,c){if(u===z)return c;while(it[u]<E[u].length){let a=E[u][it[u]],[v,w,r]=a;if(w&&l[v]===l[u]+1){let b=F(v,Math.min(c,w));if(b){a[1]-=b;E[v][r][1]+=b;return b}}it[u]++}return 0}
 for(let f;f=F(0,req);)sent+=f;}return sent;}

function test(r,s,P){let ev=[[],[]],d=r+s;
 for(let j=0;j<r;j++)for(let t=0;t<r;t++){let A=[j,...P.map(p=>p+t),j+d];for(let i=1;i<A.length;i++){let Q=[[],[]];for(let x=A[i-1];x<A[i];x++){let e=x%d;Q[e%2].push(e>>1)}for(let h=0;h<2;h++)ev[h].push([Q[h],1]);}}
 return ev;
}function auditArb(r,s,b){
 let d=r+s,E=[[],[]],c=Array(d).fill(0),u=Math.min(r,2*(s-r));
 for(let [P,w] of [[[r],2*r-u],[[s],2*r-u],[[r,b,s],2*u]]){
  for(let t=0;t<r;t++)for(let v of P)c[v+t]+=w;
  for(let j=0;j<r;j++)for(let t=0;t<r;t++){
   let A=[j,...P.map(v=>v+t),j+d];for(let i=1;i<A.length;i++){
    let Q=[[],[]];for(let x=A[i-1];x<A[i];x++){let e=x%d;Q[e%2].push(e>>1)}
    for(let p=0;p<2;p++)if(Q[p].length)E[p].push([Q[p],w]);
   }
  }
 }
 return {E,c,demand:8*r*r,scale:2*r*r*r};
}
function checkFlo(E,m,demand){
 for(let p=0;p<2;p++)if(flow(m,E[p],demand)!==m*demand)throw Error('Missing small deletion demand');
}
if(process.argv.includes('--negative')){
 checkFlo(test(3,9,[3,6,9]),6,6);
 process.exit(0);
}
for(let [r,s,P] of [[3,7,[3,5,7]],[3,11,[3,5,7,9,11]],[5,11,[5,8,11]]]){
 checkFlo(test(r,s,P),(r+s)/2,2*r);
}
{let a=auditArb(7,11,8);checkFlo(a.E,9,a.demand);}
for(let [r,s,bs,P] of [[3,5,[4],[3,6]],[5,9,[6,8],[5,7,10,12]]]){
 const R=bs.map(b=>auditArb(r,s,b)),{demand,scale}=R[0],n=R.length,m=(r+s)/2,k=4;
 const E=R[0].E.map((_,p)=>R.flatMap(a=>a.E[p]).map(([q,w])=>[q,k*w]));
 for(let p=0;p<2;p++)for(let x of P)if(x%2===p)E[p].push([[x>>1],n*k*scale/P.length]);
 checkFlo(E,m,k*n*demand);
}


}
{

function flow(m,e,demand){
 let n=e.length+m+2,z=n-1,E=Array.from({length:n},()=>[]);
 function add(u,v,c){E[u].push([v,c,E[v].length]);E[v].push([u,0,E[u].length-1]);}
 let req=demand.reduce((s,x)=>s+x,0); e.forEach(([P,w],i)=>{add(0,1+i,w);for(let x of P)add(1+i,1+e.length+x,req)});
 for(let i=0;i<m;i++)add(1+e.length+i,z,demand[i]);
 let sent=0;
 while(1){let l=Array(n).fill(-1),L=[0];l[0]=0;for(let u of L)for(let [v,c] of E[u])if(c&&l[v]<0){l[v]=l[u]+1;L.push(v)}if(l[z]<0)break;
 let it=Array(n).fill(0);function F(u,c){if(u===z)return c;while(it[u]<E[u].length){let a=E[u][it[u]],[v,w,r]=a;if(w&&l[v]===l[u]+1){let b=F(v,Math.min(c,w));if(b){a[1]-=b;E[v][r][1]+=b;return b}}it[u]++}return 0}
 for(let f;f=F(0,req);)sent+=f;}return sent;}


function residual(r,p,fix=true) {
 let E=[],d=4*r,m=d/2,need=Array(m).fill(0),scale=(r*r-1)/4;
 const Q=(lo,hi)=>Array.from({length:hi-lo},(_,k)=>(lo+k+d)%d).filter(e=>e%2===p).map(e=>e>>1);
 for(let j=0;j<r;j++){
  for(let P of [Q(j,r+j),Q(-r+j,j)])for(let x of P)need[x]+=r*scale/P.length;
  for(let t=0;t<r;t++)for(let P of [Q(j,r+t),Q(-r+t,j)])if(P.length)E.push([P,scale]);}
 let dest=((r+p+1)>>1);if(fix)E.push([[dest],scale]);
 return {m,E,need,scale};
}
for(let p=0;p<2;p++)for(let u=p?3:4;u<=7;u+=2){
 const {m,E,need,scale}=residual(3,p,false);
 for(let t=0;t<3;t++){let P=[];for(let e=3+t;e<6+t;e++)if(e%2===p)P.push(e>>1);for(let x of P)need[x]+=3*scale/P.length;E.push([P,3*scale]);}
 E.push([[u>>1],scale]);
 if(flow(m,E,need)!==54||need.reduce((a,b)=>a+b,0)!==54)throw Error('r=3 local relocation certificate failed');
}


}
{

function fill(k,p,u,v,verify=false) {
 const r=2*k+1,z=k*(k+1), C=x=>Math.max(0,Math.min(x,r));
 let ev=C(r+1-p-2*u)*C(2*v+p-r+1)+C(1-p-2*u)*C(2*v+p+1);
 let empty=p?k:0;
 if(u<=empty&&empty<=v)ev--;
 if(u<=k+1&&k+2<=v)ev++;
 const q=(x)=>Math.ceil((x-p)/2);
 const T=x=>x>0?x*(x+1)/2:0;
 let pref=(w)=>{let out=0;for(let base of [-r,0])for(let j=0;j<2;j++){let L=q(base+j),n=q(base+j+r)-L,N=k+1-j;
 let a=w-L;
 out+=r*(z/n)*(T(a)-T(a-N)-T(a-n)+T(a-N-n));
 }return out};
 return ev*z-pref(v)+pref(u);
}
function candidate(k,p) {
 const r=2*k+1,lo=Math.ceil((-r-p)/2),hi=Math.ceil((2*r-1-p)/2),z=p?k:0;
 let U=[lo,k,z,z+1,k+1,k+2],V=[0,hi,z-1,z,k+1,k+2];
 for(let b of [r+1-p,1-p])for(let a of [0,r])for(let f of [Math.floor,Math.ceil])U.push(f((b-a)/2));
 for(let b of [p-r+1,p+1])for(let a of [0,r])for(let f of [Math.floor,Math.ceil])V.push(f((a-b)/2));
 let R=[];for(let u of U)for(let v of V)R.push([u,v]);for(let x of [-1,0,k-1,k,k+1])R.push([x,x+1]);return R;
}

function switches(k,p,u,v) {
 const r=2*k+1,z=p?k:0,lo=Math.ceil((-r-p)/2),hi=Math.ceil((2*r-1-p)/2);
 const clips=[r+1-p-2*u,2*v+p-r+1,1-p-2*u,2*v+p+1];
 let f=[u-lo,hi-v,v-u-1,z-u,v-z,k+1-u,v-(k+2),...clips,...clips.map(x=>x-r)];
 const q=x=>Math.ceil((x-p)/2);
 for(let x of [u,v])for(let a of [-r,0])for(let j of [0,1]) {
  let L=q(a+j),n=q(a+j+r)-L,N=k+1-j;
  for(let off of [0,N,n,N+n])f.push(x-L-off);
 }return f;
}
let n=0,err=[];
for(let p of [0,1]) {
 for(let k=2;k<8;k++)for(let [u,v] of candidate(k,p))if(switches(k,p,u,v).slice(0,3).every(a=>a>=0)){n++;if(fill(k,p,u,v)>0)err.push([k,p,u,v]);}
 const A=Array.from({length:5},(_,i)=>candidate(8+i,p));
 for(let i=0;i<A[0].length;i++){
  const S0=switches(8,p,...A[0][i]),S1=switches(9,p,...A[1][i]);
  const slopes=S1.map((x,j)=>x-S0[j]);if(S0.some((x,j)=>x*slopes[j]<0||x===0&&slopes[j]<0)){err.push(["unstable",p,i,S0,slopes]);continue;}
  if(S0.slice(0,3).some(x=>x<0))continue;
  let L=A.map((a,j)=>fill(8+j,p,...a[i]));
  while(L.length){if(L[0]>0)err.push(["positive",p,i,L[0]]);L=L.slice(1).map((x,k)=>x-L[k]);}
  n++;
 }
}
if(n!==1690||err.length)throw Error(JSON.stringify({n,err}));console.log('Wide residual candidates:',n);

}
{

function make(k,p) {
 const r=2*k+1,s=r+2,d=r+s,m=d/2,C=z=>Math.min(r,Math.max(0,z)), Q=x=>Math.ceil((x-p)/2),Z=p?k:0;
 let A=[0,m-1],B=[];
 let starts=[Q(r),Q(r+1)],ends=[Q(2*r),Q(2*r+1)];
 let fix=[Q(r),Q(2*r)].filter((q,i)=>(i?r*2:r)%2===p);
 const L=[r,s], shifts=[-m,0,m,2*m];
 const counts=(u,v,L,E)=>Math.max(0,Math.min(v,E)-Math.max(u,L));
 function gain(u,v) {
  let n=0;
  for(let t of shifts) {
   let x=u-t,y=v-t;
   for(let l of L){let w=l===r?2*r+4:2*r-4;
    n+=w*(C(r+1-p-2*x)*C(2*y+p-l+1)+C(r-l+1-p-2*x)*C(2*y+p+1));
    if(l===r&&x<=Z&&y>=Z)n-=w;
   }
   for(let j=0;j<2;j++)n+=8*r*counts(x,y,starts[j],ends[j]);
   for(let z of fix)if(x<=z&&y>=z+1)n+=2*r+4;
  }
  return n-8*r*r*(v-u);
 }
 let rf=x=>[Math.floor(x/2),Math.ceil(x/2)];
 for(let t of shifts){
  for(let l of L) {
   for(let b of [r+1-p,r-l+1-p])for(let w of [0,r])for(let x of rf(b-w))A.push(x+t);
   for(let b of [p-l+1,p+1])for(let w of [0,r])for(let y of rf(w-b))B.push(y+t);
  }
  for(let v of [Z,Z+1,...starts,...ends,...fix,...fix.map(z=>z+1)]) A.push(v+t);
  for(let v of [Z-1,Z,...starts,...ends,...fix,...fix.map(z=>z+1)]) B.push(v+t);
 }
 return {r,m,A,B,gain};
}

function pts(k,p) {
 let {m,A,B}=make(k,p),R=[];
 for(let u of A)for(let v of B)R.push([u,v]);
 for(let c of [1,m-1]) for(let a of [...A,...B.map(x=>x-c)])for(let d=-2;d<=2;d++)R.push([a+d,a+d+c]);
 return R;
}
function sw(k,p,u,v) {
 let {r,m}=make(k,p),s=r+2,Z=p?k:0,Q=x=>Math.ceil((x-p)/2),fix=[Q(r),Q(2*r)].filter((q,i)=>(i?r*2:r)%2===p);
 let A=[u,m-1-u,v-u-1,u+m-1-v];
 for(let t of [-m,0,m,2*m]){
  let x=u-t,y=v-t;A.push(Z-x,y-Z);
  for(let l of [r,s])for(let z of [r+1-p-2*x,2*y+p-l+1,r-l+1-p-2*x,2*y+p+1])A.push(z,z-r);
  for(let i of [0,1]){
   let L=Q(r+i),E=Q(2*r+i);
   let z=[y,E,x,L];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)A.push(z[i]-z[j]);
  }
  for(let z of fix)A.push(z-x,y-z-1);
 }
 return A;
}
let count=0,err=[];
for(let p of [0,1]) {
 for(let k=2;k<12;k++)for(let [u,v] of pts(k,p))if(sw(k,p,u,v).slice(0,4).every(a=>a>=0)){count++;if(make(k,p).gain(u,v)>0)err.push([k,p,u,v]);}
 const A=Array.from({length:4},(_,i)=>pts(12+i,p));
 for(let i=0;i<A[0].length;i++){
  const S0=sw(12,p,...A[0][i]),S1=sw(13,p,...A[1][i]);
  const slopes=S1.map((x,j)=>x-S0[j]);
  if(S0.some((x,j)=>x*slopes[j]<0||x===0&&slopes[j]<0)){err.push(["unstable",p,i]);continue;}
  if(S0.slice(0,4).some(x=>x<0))continue;
  let L=A.map((a,j)=>make(12+j,p).gain(...a[i]));
  while(L.length){if(L[0]>0)err.push(["positive",p,i,L[0]]);L=L.slice(1).map((x,k)=>x-L[k]);}
  count++;
 }
}
if(count!==22227||err.length)throw Error(JSON.stringify({count,err}));console.log('Difference-two candidates:',count);

}
{

function make(k,p,D) {
 const r=2*k+1,s=r+D,d=r+s,m=d/2,C=z=>Math.min(r,Math.max(0,z)), Q=x=>Math.ceil((x-p)/2),Z=p?k:0;
 let A=[0,m-1],B=[],Ce=[1,m-1];
 let W=[],u=Math.min(r,2*D),b=r+1;
 for(let [P,w] of [[[r],2*r-u],[[s],2*r-u],[[r,b,s],2*u]]) {
  for(let i=1;i<P.length;i++)for(let j=0;j<2;j++){
   let L=Q(P[i-1]+j),len=Q(P[i]+j)-L;
   if(len)W.push([L,L+k-j,len,w*r]);
  }
 }
 const fix=D===2?[Q(r),Q(2*r)].filter((q,i)=>(i?r*2:r)%2===p):[];
 const outer=[[r,2*r+u],[s,2*r-u]], shifts=[-m,0,m,2*m];
 let switches=[];
 function gain(u,v,sw=false) {
  let n=0,S=[u,m-1-u,v-u-1,u+m-1-v];
  for(let t of shifts) {
   let x=u-t,y=v-t;
   for(let [l,w] of outer){
    let F=[r+1-p-2*x,2*y+p-l+1,r-l+1-p-2*x,2*y+p+1];
    n+=w*(C(F[0])*C(F[1])+C(F[2])*C(F[3]));S.push(...F,...F.map(z=>z-r));
    if(l===r){if(x<=Z&&y>=Z)n-=w;S.push(Z-x,y-Z);}
   }
   for(let [L,U,len,w] of W){
    n+=w*Math.max(0,Math.min(U+1,y-len+1)-Math.max(x,L));
    let F=[U+1,y-len+1,x,L];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)S.push(F[i]-F[j]);
   }
   for(let z of fix){if(x<=z&&y>=z+1)n+=2*r+4;S.push(z-x,y-z-1);}
  }
  return sw?S:n-8*r*r*(v-u);
 }
 let rf=x=>[Math.floor(x/2),Math.ceil(x/2)];
 for(let t of shifts){
  for(let [l] of outer) {
   for(let b of [r+1-p,r-l+1-p])for(let w of [0,r])for(let x of rf(b-w))A.push(x+t);
   for(let b of [p-l+1,p+1])for(let w of [0,r])for(let y of rf(w-b))B.push(y+t);
  }
  for(let [L,U,len] of W){A.push(L+t,U+1+t);B.push(L+len-1+t,U+len+t);Ce.push(len-1);}
  for(let v of [Z,Z+1,...fix,...fix.map(z=>z+1)]) A.push(v+t);
  for(let v of [Z-1,Z,...fix,...fix.map(z=>z+1)]) B.push(v+t);
 }
 return {r,m,A,B,Ce,gain};
}
function pts(k,p,D) {
 let {m,A,B,Ce}=make(k,p,D),R=[];
 for(let u of A)for(let v of B)R.push([u,v]);
 for(let c of [...new Set(Ce)]) for(let a of [...A,...B.map(x=>x-c)])for(let d=-D-1;d<=D+1;d++)R.push([a+d,a+d+c]);
 return R;
}

function desc(i,h,p) {
 let D=2*h+4,k=D+i,{m,A,B,Ce,gain}=make(k,p,D);
 return {m,A,B,Ce,gain};
}
function mixed(f,p) {
 let [a,b,c]=[[0,0],[1,0],[0,1]].map(([i,h])=>f(i,h,p)), out=new Set;
 for(let j=0;j<a.length;j++){let A=a[j],I=b[j]-A,H=c[j]-A;if(Math.min(A,I,H)<0&&Math.max(A,I,H)>0)out.add([I,H,A].join());}return [...out];
}
function diffs(i,h,p) {
 let {m,A,B,Ce,gain}=desc(i,h,p),S=[];
 for(let u of A)for(let v of B)S.push(...gain(u,v,true));
 for(let c of Ce){let X=A.concat(B.map(x=>x-c));for(let u of X){
  S.push(...gain(u,u+c,true));for(let v of X)S.push(u-v);
 }}
 return S;
}
function twocert(H,p,I=0,AI=true,AH=H>=2){
 const active=AH, K=Array.from({length:4},(_,a)=>Array.from({length:active?4-a:1},(_,b)=>desc(I+(AI?a:0),H+b,p)));
 let pts=[],good=0,fail=[],mixed=[];let order=0,zero=0;
 const V=(a,b)=>K[a][b], evaluate=(kind,u,v)=>{
  let x=u(0,0),y=v(0,0),m=V(0,0).m;
  let X=[x,m-1-x,y-x-1,m-1-y+x],C=V(1,0),D=active?V(0,1):V(0,0);
  let q=u(1,0),w=v(1,0),s=active?u(0,1):x,t=active?v(0,1):y;
  let XI=[q,C.m-1-q,w-q-1,C.m-1-w+q],XH=[s,D.m-1-s,t-s-1,D.m-1-t+s];
  if(X.some((z,i)=>Math.min(z,XI[i]-z,XH[i]-z)<0&&Math.max(z,XI[i]-z,XH[i]-z)>0))mixed.push([kind,"feas"]);
  if(X.some(z=>z<0))return;
  let ai=!X.some((z,i)=>XI[i]<z),bh=active&&!X.some((z,i)=>XH[i]<z);
  let F=(a,b)=>V(a,b).gain(u(a,b),v(a,b),true);
  let f0=F(0,0),f1=F(ai?1:0,0),f2=F(0,bh?1:0);
  const step=(f0.length-4)/4;
  for(let t=0;t<4;t++)for(let j of [12+step*t,13+step*t])
   if(f0[j]===0&&Math.min(f1[j],f2[j])<0)zero++;
  if(f0.some((x,j)=>{let a=f1[j]-x,b=f2[j]-x;return (x>0&&(a<0||b<0))||(x<0&&(a>0||b>0))||(x===0&&Math.min(a,b)<0&&Math.max(a,b)>0);}))mixed.push([kind,"expr"]);
  let data=Array.from({length:4},(_,a)=>Array.from({length:4-a},(_,b)=>kind(a&&ai?a:0,b&&bh?b:0)));
  function dt(a,b){let d=data.slice(0,a+1).map(row=>row.slice(0,b+1));for(let i=0;i<a;i++)d=d.slice(1).map((x,j)=>x.map((y,k)=>y-d[j][k]));
    let z=d[0];for(let j=0;j<b;j++)z=z.slice(1).map((x,i)=>x-z[i]);return z[0];}
  good++;for(let a=0;a<=3;a++)for(let b=0;b<=3-a;b++)if(dt(a,b)>0){fail.push({x,y,a,b,v:dt(a,b)});return;}
 };
 const R=V(0,0);
 for(let a=0;a<R.A.length;a++)for(let b=0;b<R.B.length;b++){
  let U=(i,j)=>V(i,j).A[a], W=(i,j)=>V(i,j).B[b];
  evaluate((i,j)=>V(i,j).gain(U(i,j),W(i,j)),U,W);
 }
 for(let c=0;c<R.Ce.length;c++){
  const C=(i,j)=>V(i,j).Ce[c];
  const U=(z,i,j)=>z<R.A.length?V(i,j).A[z]:V(i,j).B[z-R.A.length]-C(i,j);
  const v=V(1,active?1:0), cc=C(1,active?1:0);
  const I=Array.from({length:R.A.length+R.B.length},(_,j)=>j).sort((a,b)=>U(a,1,active?1:0)-U(b,1,active?1:0));
  for(let z=0;z<I.length;z++){
   const a=I[z],X=(i,j)=>U(a,i,j),Y=(i,j)=>X(i,j)+C(i,j);
   evaluate((i,j)=>V(i,j).gain(X(i,j),Y(i,j)),X,Y);
   if(z===I.length-1)continue;
   const b=I[z+1],W=(i,j)=>U(b,i,j),T=(i,j)=>W(i,j)+C(i,j);
   const len=W(0,0)-X(0,0),lenI=W(1,0)-X(1,0)-len,lenH=active?W(0,1)-X(0,1)-len:0;
   if(Math.min(len,lenI,lenH)<0)order++;
   for(let [u,v] of [[W,T],[(i,j)=>(X(i,j)+W(i,j))/2,(i,j)=>(Y(i,j)+T(i,j))/2]]){
    let F=(a,b)=>V(a,b).gain(u(a,b),v(a,b),true), f0=F(0,0),f1=F(1,0),f2=F(0,active?1:0),step=(f0.length-4)/4;
    for(let t=0;t<4;t++)for(let j of [12+step*t,13+step*t])
      if(f0[j]===0&&Math.min(f1[j],f2[j])<0)zero++;
    if(f0.some((x,j)=>Math.min(x,f1[j]-x,f2[j]-x)<0&&Math.max(x,f1[j]-x,f2[j]-x)>0))mixed.push(["mid"]);
   }
   if(len<=1&&lenI===0&&lenH===0)continue;
   function B(i,j){let q=V(i,j);return 4*q.gain((X(i,j)+W(i,j))/2,(Y(i,j)+T(i,j))/2)-q.gain(X(i,j),Y(i,j))-q.gain(W(i,j),T(i,j));}
   // Require the whole segment in range; geometry includes u=0,m-1.
   const max=(i,j)=>V(i,j).m-1;
   if(W(0,0)>max(0,0)||W(1,0)>max(1,0)||active&&W(0,1)>max(0,1))continue;
   evaluate(B,X,Y);
  }
 }
 return {H,p,I,AI,AH,good,order,zero,mixed:mixed.length,fail:fail.length,examples:fail.slice(0,4)};
}

let n=0;for(let H of [0,1,2])for(let p of [0,1])for(let i of [0,1]){let q=twocert(H,p,i,!!i);if(q.mixed||q.order||q.zero||q.fail)throw Error(JSON.stringify(q));n+=q.good;}if(n!==12496)throw Error(String(n));console.log('Narrow Bernstein candidates:',n);


}
for(let ea=0;ea<2;ea++)for(let eb=0;eb<2;eb++){

function make(k,p,D) {
 const r=2*k+1,s=r+D,d=r+s,m=d/2,C=z=>Math.min(r,Math.max(0,z)), Q=x=>Math.ceil((x-p)/2),Z=p?k:0;
 let A=[0,m-1],B=[],Ce=[1,m-1];
 let W=[],u=Math.min(r,2*D),b=r+D/2-((D/2+1)%2);
 for(let [P,w] of [[[r],2*r-u],[[s],2*r-u],[[r,b,s],2*u]]) {
  for(let i=1;i<P.length;i++)for(let j=0;j<2;j++){
   let L=Q(P[i-1]+j),len=Q(P[i]+j)-L;
   if(len)W.push([L,L+k-j,len,w*r]);
  }
 }
 const fix=D===2?[Q(r),Q(2*r)].filter((q,i)=>(i?r*2:r)%2===p):[];
 const outer=[[r,2*r+u],[s,2*r-u]], shifts=[-m,0,m,2*m];
 let switches=[];
 function gain(u,v,sw=false) {
  let n=0,S=[u,m-1-u,v-u-1,u+m-1-v];
  for(let t of shifts) {
   let x=u-t,y=v-t;
   for(let [l,w] of outer){
    let F=[r+1-p-2*x,2*y+p-l+1,r-l+1-p-2*x,2*y+p+1];
    n+=w*(C(F[0])*C(F[1])+C(F[2])*C(F[3]));S.push(...F,...F.map(z=>z-r));
    if(l===r){if(x<=Z&&y>=Z)n-=w;S.push(Z-x,y-Z);}
   }
   for(let [L,U,len,w] of W){
    n+=w*Math.max(0,Math.min(U+1,y-len+1)-Math.max(x,L));
    let F=[U+1,y-len+1,x,L];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)S.push(F[i]-F[j]);
   }
   for(let z of fix){if(x<=z&&y>=z+1)n+=2*r+4;S.push(z-x,y-z-1);}
  }
  return sw?S:n-8*r*r*(v-u);
 }
 let rf=x=>[Math.floor(x/2),Math.ceil(x/2)];
 for(let t of shifts){
  for(let [l] of outer) {
   for(let b of [r+1-p,r-l+1-p])for(let w of [0,r])for(let x of rf(b-w))A.push(x+t);
   for(let b of [p-l+1,p+1])for(let w of [0,r])for(let y of rf(w-b))B.push(y+t);
  }
  for(let [L,U,len] of W){A.push(L+t,U+1+t);B.push(L+len-1+t,U+len+t);Ce.push(len-1);}
  for(let v of [Z,Z+1,...fix,...fix.map(z=>z+1)]) A.push(v+t);
  for(let v of [Z-1,Z,...fix,...fix.map(z=>z+1)]) B.push(v+t);
 }
 return {r,m,A,B,Ce,gain};
}
function pts(k,p,D) {
 let {m,A,B,Ce}=make(k,p,D),R=[];
 for(let u of A)for(let v of B)R.push([u,v]);
 for(let c of [...new Set(Ce)]) for(let a of [...A,...B.map(x=>x-c)])for(let d=-D-1;d<=D+1;d++)R.push([a+d,a+d+c]);
 return R;
}

function desc(i,h,p) {
 let a=2*i+ea,b=2*h+eb,l=a+1+b,D=2*l,k=l+a,{m,A,B,Ce,gain}=make(k,p,D);
 return {m,A,B,Ce,gain};
}
function mixed(f,p) {
 let [a,b,c]=[[0,0],[1,0],[0,1]].map(([i,h])=>f(i,h,p)), out=new Set;
 for(let j=0;j<a.length;j++){let A=a[j],I=b[j]-A,H=c[j]-A;if(Math.min(A,I,H)<0&&Math.max(A,I,H)>0)out.add([I,H,A].join());}return [...out];
}
function diffs(i,h,p) {
 let {m,A,B,Ce,gain}=desc(i,h,p),S=[];
 for(let u of A)for(let v of B)S.push(...gain(u,v,true));
 for(let c of Ce){let X=A.concat(B.map(x=>x-c));for(let u of X){
  S.push(...gain(u,u+c,true));for(let v of X)S.push(u-v);
 }}
 return S;
}
function twocert(H,p,I=0,AI=true,AH=H>=2,phi=null){
 const active=AH, K=Array.from({length:4},(_,a)=>Array.from({length:active?4-a:1},(_,b)=>desc(...(phi?phi(AI?a:0,AH?b:0):[I+(AI?a:0),H+b]),p)));
 let pts=[],good=0,fail=[],mixed=[];let order=0,zero=0;
 const V=(a,b)=>K[a][b], evaluate=(kind,u,v)=>{
  let x=u(0,0),y=v(0,0),m=V(0,0).m;
  let X=[x,m-1-x,y-x-1,m-1-y+x],C=V(1,0),D=active?V(0,1):V(0,0);
  let q=u(1,0),w=v(1,0),s=active?u(0,1):x,t=active?v(0,1):y;
  let XI=[q,C.m-1-q,w-q-1,C.m-1-w+q],XH=[s,D.m-1-s,t-s-1,D.m-1-t+s];
  if(X.some((z,i)=>Math.min(z,XI[i]-z,XH[i]-z)<0&&Math.max(z,XI[i]-z,XH[i]-z)>0))mixed.push([kind,"feas"]);
  if(X.some(z=>z<0))return;
  let ai=!X.some((z,i)=>XI[i]<z),bh=active&&!X.some((z,i)=>XH[i]<z);
  let F=(a,b)=>V(a,b).gain(u(a,b),v(a,b),true);
  let f0=F(0,0),f1=F(ai?1:0,0),f2=F(0,bh?1:0);
  const step=(f0.length-4)/4;
  for(let t=0;t<4;t++)for(let j of [12+step*t,13+step*t])
   if(f0[j]===0&&Math.min(f1[j],f2[j])<0)zero++;
  if(f0.some((x,j)=>{let a=f1[j]-x,b=f2[j]-x;return (x>0&&(a<0||b<0))||(x<0&&(a>0||b>0))||(x===0&&Math.min(a,b)<0&&Math.max(a,b)>0);}))mixed.push([kind,"expr"]);
  let data=Array.from({length:4},(_,a)=>Array.from({length:4-a},(_,b)=>kind(a&&ai?a:0,b&&bh?b:0)));
  function dt(a,b){let d=data.slice(0,a+1).map(row=>row.slice(0,b+1));for(let i=0;i<a;i++)d=d.slice(1).map((x,j)=>x.map((y,k)=>y-d[j][k]));
    let z=d[0];for(let j=0;j<b;j++)z=z.slice(1).map((x,i)=>x-z[i]);return z[0];}
  good++;for(let a=0;a<=3;a++)for(let b=0;b<=3-a;b++)if(dt(a,b)>0){fail.push({x,y,a,b,v:dt(a,b)});return;}
 };
 const R=V(0,0);
 const key=(f,i)=>[f(0,0,i),f(1,0,i),f(0,active?1:0,i)].join();
 const uniq=(n,f)=>{let S=new Set;return Array.from({length:n},(_,i)=>i).filter(i=>{let x=key(f,i);if(S.has(x))return false;S.add(x);return true;});};
 const aa=uniq(R.A.length,(i,j,z)=>V(i,j).A[z]),bb=uniq(R.B.length,(i,j,z)=>V(i,j).B[z]),dd=uniq(R.Ce.length,(i,j,z)=>V(i,j).Ce[z]);
 for(let a of aa)for(let b of bb){
  let U=(i,j)=>V(i,j).A[a], W=(i,j)=>V(i,j).B[b];
  evaluate((i,j)=>V(i,j).gain(U(i,j),W(i,j)),U,W);
 }
 for(let c of dd){
  const C=(i,j)=>V(i,j).Ce[c];
  const U=(z,i,j)=>z<R.A.length?V(i,j).A[z]:V(i,j).B[z-R.A.length]-C(i,j);
  const v=V(1,active?1:0), cc=C(1,active?1:0);
  const Q=[...aa,...bb.map(i=>R.A.length+i)], I=uniq(Q.length,(i,j,z)=>U(Q[z],i,j)).map(z=>Q[z]).sort((a,b)=>U(a,1,active?1:0)-U(b,1,active?1:0));
  for(let z=0;z<I.length;z++){
   const a=I[z],X=(i,j)=>U(a,i,j),Y=(i,j)=>X(i,j)+C(i,j);
   evaluate((i,j)=>V(i,j).gain(X(i,j),Y(i,j)),X,Y);
   if(z===I.length-1)continue;
   const b=I[z+1],W=(i,j)=>U(b,i,j),T=(i,j)=>W(i,j)+C(i,j);
   const len=W(0,0)-X(0,0),lenI=W(1,0)-X(1,0)-len,lenH=active?W(0,1)-X(0,1)-len:0;
   if(Math.min(len,lenI,lenH)<0)order++;
   for(let [u,v] of [[W,T],[(i,j)=>(X(i,j)+W(i,j))/2,(i,j)=>(Y(i,j)+T(i,j))/2]]){
    let F=(a,b)=>V(a,b).gain(u(a,b),v(a,b),true), f0=F(0,0),f1=F(1,0),f2=F(0,active?1:0),step=(f0.length-4)/4;
    for(let t=0;t<4;t++)for(let j of [12+step*t,13+step*t])
      if(f0[j]===0&&Math.min(f1[j],f2[j])<0)zero++;
    if(f0.some((x,j)=>Math.min(x,f1[j]-x,f2[j]-x)<0&&Math.max(x,f1[j]-x,f2[j]-x)>0))mixed.push(["mid"]);
   }
   if(len<=1&&lenI===0&&lenH===0)continue;
   function B(i,j){let q=V(i,j);return 4*q.gain((X(i,j)+W(i,j))/2,(Y(i,j)+T(i,j))/2)-q.gain(X(i,j),Y(i,j))-q.gain(W(i,j),T(i,j));}
   // Require the whole segment in range; geometry includes u=0,m-1.
   const max=(i,j)=>V(i,j).m-1;
   if(W(0,0)>max(0,0)||W(1,0)>max(1,0)||active&&W(0,1)>max(0,1))continue;
   evaluate(B,X,Y);
  }
 }
 return {H,p,I,AI,AH,good,order,zero,mixed:mixed.length,fail:fail.length,examples:fail.slice(0,4)};
}

let parts=[['up',(x,y)=>[5+x+y,2+y],1,1],['down',(x,y)=>[2+x,5+x+y],1,1]];
for(let d=-2;d<=2;d++)parts.push(['diag'+d,(x,y)=>[2+x+Math.max(d,0),2+x+Math.max(-d,0)],1,0]);
for(let v=0;v<2;v++){
 parts.push(['x'+v,(x,y)=>[v,6+y],0,1],['y'+v,(x,y)=>[6+x,v],1,0]);
}
for(let i=0;i<6;i++)for(let j=0;j<6;j++)if(Math.min(i,j)<2)parts.push(['p'+i+':'+j,()=>[i,j],0,0]);
let bad=[],n=0;
for(let p of [0,1])for(let [name,f,X,Y] of parts){
 let q=twocert(2,p,0,!!X,!!Y,f);
 n+=q.good;if(q.mixed||q.order||q.zero||q.fail)bad.push([name,q]);
}if(bad.length||n!==[[9544,11154],[11502,10339]][ea][eb])throw Error(JSON.stringify({ea,eb,n,bad}));console.log('Middle Bernstein candidates:',ea,eb,n);


}
{

function good(pi,pa,pb){let m=pi.length,n=2*(m+1),E=Array.from({length:n},()=>[]);
 function add(u,v){E[u].push(v);E[v].push(u)}
 for(let a=0;a<m;a++)add(a+1,m+2+pi[a]);
 for(let [phase,b] of [[pa,0],[pb,m+1]])for(let i=0;i<=m;i++)if(i%2===phase)add(b+i,b+((i+1)%(m+1)));
 let seen=new Set([0]),Q=[0];for(let x of Q)for(let y of E[x])if(!seen.has(y)){seen.add(y);Q.push(y)}
 return seen.size===n;
}
function perm(A){return A.length?A.flatMap((a,i)=>perm(A.filter((_,j)=>j!==i)).map(P=>[a,...P])):[[]];}

for(let [m,want] of [[3,[6,0,0]],[5,[66,48,6]],[7,[1992,2672,376]]]){
 const cnt=[0,0,0];
 for(let pi of perm(Array.from({length:m},(_,i)=>i))){
  const F=[[good(pi,0,0),good(pi,0,1)],[good(pi,1,0),good(pi,1,1)]];
  const feas=F[0][0]&&F[1][1]||F[0][1]&&F[1][0];
  cnt[feas?0:F.flat().some(Boolean)?1:2]++;
 }
 if(cnt.some((x,i)=>x!==want[i]))throw Error('Phase table enumeration mismatch');
}


}

{

function good(pi,pa,pb){let m=pi.length,n=2*(m+1),E=Array.from({length:n},()=>[]);
 function add(u,v){E[u].push(v);E[v].push(u)}
 for(let a=0;a<m;a++)add(a+1,m+2+pi[a]);
 for(let [phase,b] of [[pa,0],[pb,m+1]])for(let i=0;i<=m;i++)if(i%2===phase)add(b+i,b+((i+1)%(m+1)));
 let seen=new Set([0]),Q=[0];for(let x of Q)for(let y of E[x])if(!seen.has(y)){seen.add(y);Q.push(y)}
 return seen.size===n;
}
function perm(A){return A.length?A.flatMap((a,i)=>perm(A.filter((_,j)=>j!==i)).map(P=>[a,...P])):[[]];}

function compatible(P){
 return good(P,0,0)&&good(P,1,1)||good(P,0,1)&&good(P,1,0);
}
function doubled(P,B,flip){
 const I=[];
 for(let i=0;i<5;i++)for(let t=0;t<1+Number(B.includes(i));t++)I.push([i,t]);
 const O=I.slice().sort((x,y)=>P[x[0]]-P[y[0]]||(flip?-1:1)*(x[1]-y[1]));
 return compatible(I.map(x=>O.indexOf(x)));
}
const counts=[0,0,0,0];
for(let P of perm([0,1,2,3,4])){
 if(compatible(P)){counts[0]++;continue;}
 let found=false;
 for(let q of [2,4]){
  for(let b=0;b<32;b++){
   const B=[0,1,2,3,4].filter(i=>(b>>i)&1);
   if(B.length===q&&[0,1].every(f=>doubled(P,B,f))){found=true;break;}
  }
  if(found){counts[q/2]++;break;}
 }
 if(!found)counts[3]++;
}
if(counts.some((x,i)=>x!==[66,42,0,12][i]))throw Error('doubled-band coverage mismatch');
console.log('Five-band permutations with zero/two/four/no compatible duplicated bands:',...counts);
}

console.log('PASS arbitrary thin ladders and phase-compatible thick bands');
