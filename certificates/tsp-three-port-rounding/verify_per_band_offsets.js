if(process.argv.includes('--negative')){
 let gamma=[1,2,0],r=3;
 for(let j=0;j<r;j++)if(r+gamma[j]-j<2)throw Error('empty B support at a forbidden boundary');
 process.exit(0);
}

function perm(A){return A.length?A.flatMap((a,i)=>perm(A.filter((_,j)=>j!==i)).map(P=>[a,...P])):[[]];}
function shape(P,a,b){
 const m=P.length,n=2*(m+1),O=[[-1,...Array.from({length:m},(_,i)=>i)],[-1,...Array.from({length:m},(_,i)=>P.indexOf(i))]];
 const E=Array.from({length:n},()=>[]),add=(u,v)=>{E[u].push(v);E[v].push(u)};
 for(let i=0;i<m;i++)add(i+1,m+2+P[i]);
 for(let [ph,h] of [[a,0],[b,1]])for(let i=0;i<=m;i++)if(i%2===ph)add(h*(m+1)+i,h*(m+1)+(i+1)%(m+1));
 let C=Array(n).fill(-1),k=0;for(let j=0;j<n;j++)if(C[j]<0){let Q=[j];C[j]=k;for(let x of Q)for(let y of E[x])if(C[y]<0){C[y]=k;Q.push(y)}k++}
 const T=O.map((A,h)=>A.flatMap((u,i)=>{let x=C[h*(m+1)+i],y=C[h*(m+1)+(i+1)%(m+1)];return x===y?[]:[[u,A[(i+1)%(m+1)],x,y]]}));
 return {k,T,C};
}
function options(P,S) {
 const {T}=S,R=[];
 for(let [a,b,x,y] of T[0])for(let [c,d,u,v] of T[1]){
  if(Math.min(a,b,c,d)<0||(a-P[c])%2)continue;
  if(!(x===u&&y===v||x===v&&y===u))continue;
  const safe=(i,j,p)=>!T[1-p].some(t=>t[j]===i);
  if(a!==c&&!(safe(a,0,0)&&safe(c,0,1)))continue;
  if(b!==d&&!(safe(b,1,0)&&safe(d,1,1)))continue;
  let mask=(1<<(2*a))|(1<<(2*c))|(1<<(2*b+1))|(1<<(2*d+1));
  R.push({mask,x,y,ab:[a,b,c,d]});
 }
 return R;
}
function solver(P,C){
 let S=[shape(P,0,C),shape(P,1,1^C)],G=S.map(s=>options(P,s)),ans=null;
 const m=P.length;
 function rec(h,i,mask,F,A){
  if(h===2){let unused=[];for(let j=0;j<m;j++)if(((mask>>(2*j))&3)!==3)unused.push([j,(mask>>(2*j))&3]);if(unused.length){ans={C,A,unused,counts:S.map(x=>x.k)};return true;}return false;}
  if(A[h].length===S[h].k-1)return rec(h+1,0,mask,h===0?Array.from({length:S[1].k},(_,i)=>i):[],A);
  for(let j=i;j<G[h].length;j++){
   const {mask:t,x,y,ab}=G[h][j]; if(t&mask||F[x]===F[y])continue;
   let Z=F.map(f=>f===F[y]?F[x]:f),B=A.map(x=>x.slice());B[h].push(ab);
   if(rec(h,j+1,mask|t,Z,B))return true;
  }
  return false;
 }
 rec(0,0,0,Array.from({length:S[0].k},(_,i)=>i),[[],[]]);return ans;
}

function compatible(P){return shape(P,0,0).k===1&&shape(P,1,1).k===1||shape(P,0,1).k===1&&shape(P,1,0).k===1}
function flag(P,B,flip){
 let I=[];for(let i=0;i<P.length;i++)for(let t=0;t<1+Number(B.includes(i));t++)I.push([i,t]);
 let O=I.slice().sort((a,b)=>P[a[0]]-P[b[0]]||((flip>>B.indexOf(a[0]))&1?-1:1)*(a[1]-b[1]));
 return compatible(I.map(x=>O.indexOf(x)));
}
for(let [m,want] of [[5,[66,42,0,0,12]],[7,[1992,2382,256,0,410]]]){
 let Bs=Array.from({length:1<<m},(_,x)=>Array.from({length:m},(_,i)=>i).filter(i=>x>>i&1)).filter(B=>B.length%2===0&&B.length<m).sort((a,b)=>a.length-b.length),cnt=[0,0,0,0,0];
 for(let P of perm(Array.from({length:m},(_,i)=>i))){
  let B=Bs.find(B=>Array.from({length:1<<B.length},(_,i)=>i).every(i=>flag(P,B,i)));
  if(B)cnt[B.length/2]++;else cnt[4]++;
 }
 if(cnt.some((x,i)=>x!==want[i]))throw Error(JSON.stringify({m,cnt}));
 console.log({m,cnt});
}
for(let r of [3,5,7,9,21,101])for(let p of [0,1]){
 let k=(r-1)/2,z=k*(k+1),D=Array(r+1).fill(0),C=x=>Math.min(r,Math.max(0,x));
 for(let j=0;j<r;j++){
  let A=[];for(let e=j;e<j+r;e++)if(e%2===p)A.push(e>>1);for(let x of A)D[x]+=z/A.length;
 }
 for(let a=0;a<r;a++)for(let b=a+1;b<=r;b++){
  let u=C(r+1-p-2*a),v=C(2*b+p-r+1),d=D.slice(a,b).reduce((a,b)=>a+b,0);
  if(d<z*Math.min(u,v))throw Error(JSON.stringify({r,p,a,b,u,v,d}));
 }
}
console.log('PASS latent band offset topology and arc arithmetic');
