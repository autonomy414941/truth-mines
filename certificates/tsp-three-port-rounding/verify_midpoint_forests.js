// Exact component pairing search and finite integral connector flows.
// Finite arithmetic stays within Number's integer precision.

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

function augsolver(P,B,C){
 let m=P.length,list=[],D=new Set(B);
 for(let i=0;i<m;i++)for(let t=0;t<1+Number(D.has(i));t++)list.push([i,t]);
 const ord=list.slice().sort((x,y)=>P[x[0]]-P[y[0]]||x[1]-y[1]),R=list.map(x=>ord.indexOf(x));
 let S=[shape(R,0,C),shape(R,1,1^C)];
 const map=x=>x<0?x:list[x][0];
 for(let A of S)A.T=A.T.map(U=>U.map(([u,v,x,y])=>[map(u),map(v),x,y]));
 let G=S.map(A=>options(P,A).filter(o=>!o.ab.some(x=>D.has(x)))),ans=null;
 function rec(h,i,mask,F,A){
  if(h===2){let unused=[];for(let j=0;j<m;j++)if(!D.has(j)&&((mask>>(2*j))&3)!==3)unused.push([j,(mask>>(2*j))&3]);if(unused.length){ans={B,C,A,unused,counts:S.map(x=>x.k)};return true;}return false;}
  if(A[h].length===S[h].k-1)return rec(h+1,0,mask,h===0?Array.from({length:S[1].k},(_,i)=>i):[],A);
  for(let j=i;j<G[h].length;j++){
   let {mask:t,x,y,ab}=G[h][j];if(t&mask||F[x]===F[y])continue;
   let Z=F.map(f=>f===F[y]?F[x]:f),Q=A.map(x=>x.slice());Q[h].push(ab);
   if(rec(h,j+1,mask|t,Z,Q))return true;
  }
  return false;
 }
 rec(0,0,0,Array.from({length:S[0].k},(_,i)=>i),[[],[]]);return ans;
}
function certify(m){
 const bs=[0,2,4,6].filter(n=>n<m).map(n=>Array.from({length:1<<m},(_,x)=>Array.from({length:m},(_,i)=>i).filter(i=>x>>i&1)).filter(B=>B.length===n));
 let cnt=Array(bs.length+1).fill(0),ex=[],hist={},special=[];
 for(let P of perm(Array.from({length:m},(_,i)=>i))){
  let out=null,k=0;while(k<bs.length&&!out){
   for(let B of bs[k])if(out=augsolver(P,B,0)||augsolver(P,B,1))break;
   if(!out)k++;
  }
  cnt[k]++;
  if(!out){if(ex.length<3)ex.push(P);}
  else if(k>0&&out.A.flat().length){let j=k+','+out.A.flat().length;hist[j]=(hist[j]??0)+1;
   if(special.length<2)special.push({P,out});}
 }
 return {m,cnt,ex,hist,special};
}

function singles(P,A,D){
 const R=[],{T}=A;
 for(let h of [0,1])for(let [a,b,x,y] of T[h]){
  if(a<0||b<0||D.has(a)||D.has(b))continue;
  let pos=h?P[a]:a;
  if(((pos+1)&1)===(1-h))continue;
  if((P[a]-a)%2&&T[1-h].some(U=>U[0]===a))continue;
  if((P[b]-b)%2&&T[1-h].some(U=>U[1]===b))continue;
  R.push({a,b,x,y,h,mask:(1<<(2*a))|(1<<(2*b+1))});
 }
 const O=[];
 for(let i=0;i<R.length;i++)for(let j=i+1;j<R.length;j++){
  let a=R[i],b=R[j];if(a.mask&b.mask)continue;
  if(!(a.x===b.x&&a.y===b.y||a.x===b.y&&a.y===b.x))continue;
  O.push({mask:a.mask|b.mask,x:a.x,y:a.y,ab:[a,b],single:true});
 }
 return O;
}
function bigsolver(P,B,C){
 let m=P.length,list=[],D=new Set(B);
 for(let i=0;i<m;i++)for(let t=0;t<1+Number(D.has(i));t++)list.push([i,t]);
 const ord=list.slice().sort((x,y)=>P[x[0]]-P[y[0]]||x[1]-y[1]),R=list.map(x=>ord.indexOf(x));
 let S=[shape(R,0,C),shape(R,1,1^C)];
 const map=x=>x<0?x:list[x][0];
 for(let A of S)A.T=A.T.map(U=>U.map(([u,v,x,y])=>[map(u),map(v),x,y]));
 let G=S.map(A=>options(P,A).filter(o=>!o.ab.some(x=>D.has(x)))).concat([]), ans=null;
 for(let i=0;i<2;i++)G[i].push(...singles(P,S[i],D));
 function bands(mask){return mask|((mask&0x55555555)<<1)|((mask&0xAAAAAAAA)>>1);}
 function rec(h,i,pm,sm,F,A){
  let mask=pm|sm;
  if(h===2){let unused=[];for(let j=0;j<m;j++)if(!D.has(j)&&((mask>>(2*j))&3)!==3)unused.push([j,(mask>>(2*j))&3]);if(unused.length){ans={B,C,A,unused,counts:S.map(x=>x.k)};return true;}return false;}
  if(A[h].length===S[h].k-1)return rec(h+1,0,pm,sm,h===0?Array.from({length:S[1].k},(_,i)=>i):[],A);
  for(let j=i;j<G[h].length;j++){
   let {mask:t,x,y,ab,single}=G[h][j];if(t&mask||F[x]===F[y]||single&&(bands(t)&pm)||!single&&(bands(t)&sm))continue;
   let Z=F.map(f=>f===F[y]?F[x]:f),Q=A.map(x=>x.slice());Q[h].push(ab);
   if(rec(h,j+1,single?pm:pm|t,single?sm|t:sm,Z,Q))return true;
  }
  return false;
 }
 rec(0,0,0,0,Array.from({length:S[0].k},(_,i)=>i),[[],[]]);return ans;
}
function leftovers(m){
 const bs=[0,2,4,6].filter(n=>n<m).flatMap(n=>Array.from({length:1<<m},(_,x)=>Array.from({length:m},(_,i)=>i).filter(i=>x>>i&1)).filter(B=>B.length===n));
 const left=perm(Array.from({length:m},(_,i)=>i)).filter(P=>!bs.some(B=>augsolver(P,B,0)||augsolver(P,B,1)));
 const ok=[],fail=[];
 for(let P of left){
  let S;for(let B of bs)if(S=bigsolver(P,B,0)||bigsolver(P,B,1))break;
  if(S)ok.push([P,S]);else fail.push(P);
 }
 return {m,old:left.length,extra:ok.length,left:fail.length,samples:ok.slice(0,2),fail};
}

function jointPlans(P,B,C,limit=5000){
 let m=P.length,list=[],D=new Set(B);
 for(let i=0;i<m;i++)for(let t=0;t<1+Number(D.has(i));t++)list.push([i,t]);
 const ord=list.slice().sort((x,y)=>P[x[0]]-P[y[0]]||x[1]-y[1]),R=list.map(x=>ord.indexOf(x));
 let S=[shape(R,0,C),shape(R,1,1^C)], Q=[[],[]];
 const map=x=>x<0?x:list[x][0];
 for(let A of S)A.T=A.T.map(U=>U.map(([u,v,x,y])=>[map(u),map(v),x,y]));
 let G=S.map(A=>options(P,A).filter(o=>!o.ab.some(x=>D.has(x))));
 for(let h=0;h<2;h++){
  let V=new Map;
  function rec(i,mask,F,A){
   if(A.length===S[h].k-1){V.set(mask,A);return;}
   for(let j=i;j<G[h].length;j++){let {mask:t,x,y,ab}=G[h][j];if(t&mask||F[x]===F[y])continue;
    rec(j+1,mask|t,F.map(f=>f===F[y]?F[x]:f),[...A,ab]);}
  }
  rec(0,0,Array.from({length:S[h].k},(_,i)=>i),[]);
  if(!V.size)return [];
  Q[h]=[...V.entries()];
 }
 let out=[];
 for(let [a,A] of Q[0])for(let [b,F] of Q[1]){
  let v=Array.from({length:2*m},(_,i)=>((a>>i)&1)+((b>>i)&1)+Number(D.has(i>>1)));
  let total=B.length+A.length+F.length;
  out.push({v,total,B,C,A:[A,F]});
 }
 return out;
}
function rawleft(m){
 const bs=[0,2,4,6].filter(n=>n<m).flatMap(n=>Array.from({length:1<<m},(_,x)=>Array.from({length:m},(_,i)=>i).filter(i=>x>>i&1)).filter(B=>B.length===n));
 const left=perm(Array.from({length:m},(_,i)=>i)).filter(P=>!bs.some(B=>augsolver(P,B,0)||augsolver(P,B,1)||bigsolver(P,B,0)||bigsolver(P,B,1)));
 return {left,bs};
}

function fineOptions(P,S){
 const {T}=S,R=[];
 const flag=(i,side,p)=>{let pos=p?P[i]:i;let cut=((pos+1)&1)^(1-p);return 1<<(4*i+2*side+cut);};
 for(let [a,b,x,y] of T[0])for(let [c,d,u,v] of T[1]){
  if(Math.min(a,b,c,d)<0||(a-P[c])%2)continue;
  if(!(x===u&&y===v||x===v&&y===u))continue;
  const safe=(i,j,p)=>!T[1-p].some(t=>t[j]===i);
  if(a!==c&&!(safe(a,0,0)&&safe(c,0,1)))continue;
  if(b!==d&&!(safe(b,1,0)&&safe(d,1,1)))continue;
  let mask=flag(a,0,0)|flag(c,0,1)|flag(b,1,0)|flag(d,1,1);
  R.push({mask,x,y,ab:[a,b,c,d]});
 }
 return R;
}
function finesolver(P,B,C){
 let m=P.length,list=[],D=new Set(B);
 for(let i=0;i<m;i++)for(let t=0;t<1+Number(D.has(i));t++)list.push([i,t]);
 const ord=list.slice().sort((x,y)=>P[x[0]]-P[y[0]]||x[1]-y[1]),R=list.map(x=>ord.indexOf(x));
 let S=[shape(R,0,C),shape(R,1,1^C)];
 if(S[0].k+S[1].k-2>m-B.length-1)return null;
 const map=x=>x<0?x:list[x][0];
 for(let A of S)A.T=A.T.map(U=>U.map(([u,v,x,y])=>[map(u),map(v),x,y]));
 let G=S.map(A=>fineOptions(P,A).filter(o=>!o.ab.some(x=>D.has(x)))),ans=null;
 function rec(h,i,mask,F,A){
  if(h===2){let unused=[];for(let j=0;j<m;j++)if(!D.has(j)){let q=(mask>>>(4*j))&15;if(q!==15)unused.push([j,q]);}if(unused.length){ans={B,C,A,unused,counts:S.map(x=>x.k)};return true;}return false;}
  if(A[h].length===S[h].k-1)return rec(h+1,0,mask,h===0?Array.from({length:S[1].k},(_,i)=>i):[],A);
  for(let j=i;j<G[h].length;j++){
   let {mask:t,x,y,ab}=G[h][j];if(t&mask||F[x]===F[y])continue;
   let Z=F.map(f=>f===F[y]?F[x]:f),Q=A.map(x=>x.slice());Q[h].push(ab);
   if(rec(h,j+1,mask|t,Z,Q))return true;
  }
  return false;
 }
 rec(0,0,0,Array.from({length:S[0].k},(_,i)=>i),[[],[]]);return ans;
}

function parityVectors(P,h,C) {
 const m=P.length,base=m+1, b=j=>j===0?0:(1<<(h?P.indexOf(j-1):j-1));
 let col=i=>C.has(base*h+i);let V=[0];for(let j=1;j<=m;j++)if(col(j))V[0]^=b(j);
 for(let j=0;j<=m;j++)if(col(j)!==col((j+1)%base)){
   const edgeParity=1-h,flip=(j%2)!==edgeParity;
   let opts=flip?[b(j),b((j+1)%base)]:[0];
   if(j===0||j===m)opts.push(0);
   V=[...new Set(V.flatMap(v=>opts.map(o=>v^o)))];
 }
 return V;
}
function topology(P,a,b){
 let {C,k}=shape(P,a,b);
 for(let x=1;x<(1<<(k-1));x++){
  let U=new Set(C.flatMap((z,i)=>((x>>z)&1)?[i]:[]));
  let A=parityVectors(P,0,U),B=parityVectors(P,1,U);
  if(A.some(t=>B.includes(t)))return false;
 }
 return true;
}

function groupStates(r,P,t,a,b){
 let m=P.length,n=(m+1)*r,U=Array.from({length:m+1},(_,i)=>i*r+t), A=[];
 for(let [p,h] of [[a,0],[b,1]])for(let i=0;i<=m;i++){
  let x=U[i],v=i===m?U[0]+n:U[i+1],e=[];for(let z=x;z<v;z++)e.push(z);
  let B=e.filter(z=>z%2===1-h);A.push({e,h,opts:i%2===p?[-1]:B});
 }
 let E=P.map((p,i)=>[r*(i+1)+t,n+r*(p+1)+t]),C=[];
 for(let i=0;i<m;i++)for(let j=0;j<r;j++)if(j!==t)C.push([r*i+j,r*(i+1)+j,n+r*(P[i]+1)+j]);
 const S=new Map;
 function rec(i,old,w){
  if(i<A.length){let {e,h,opts}=A[i];for(let p of opts)rec(i+1,old.concat(e.filter(z=>z!==p).map(z=>[h*n+z%n,h*n+(z+1)%n])),w*opts.length);return;}
  let F=Array.from({length:2*n},(_,i)=>i);
  function find(i){while(F[i]!==i)i=F[i];return i;}
  for(let [a,b] of old)F[find(b)]=find(a);
  let J=[...new Set(F.map((_,i)=>find(i)))];if(J.length===1)return;
  if(J.length>3)throw Error("too many components");
  let G=Array.from({length:3},()=>[]);
  for(let [i,a,b] of C){let x=J.indexOf(find(a)),y=J.indexOf(find(b));if(x!==y)G[x+y-1].push(i);}
  G=G.filter(V=>V.length).sort((a,b)=>a[0]-b[0]);let K=J.length+':'+w+':'+G.map(q=>q.join()).join(';');
  const prior=S.get(K);
  if(prior)prior.count++;else S.set(K,{G,k:J.length-1,den:w,count:1});
 }
 rec(0,E,1);return [...S.values()];
}
function groupflow(r,m,states,scale){
 let n=2+m*r+states.length+states.reduce((s,q)=>s+q.G.length,0),z=n-1,E=Array.from({length:n},()=>[]);
 let cursor=1+m*r,total=0;
 function add(u,v,c){E[u].push([v,c,E[v].length]);E[v].push([u,0,E[u].length-1]);}
 for(let {G,k,den,count} of states){
  let w=scale*count/den;if(!Number.isSafeInteger(w))throw Error("inexact scale");
  let u=cursor++;add(0,u,k*w);total+=k*w;
  for(let g of G){let v=cursor++;add(u,v,w);for(let e of g)add(v,1+e,w);}
 }
 for(let i=0;i<m*r;i++)add(1+i,z,scale);
 let sent=0;
 while(1){
  let l=Array(n).fill(-1),L=[0];l[0]=0;for(let u of L)for(let [v,c] of E[u])if(c&&l[v]<0){l[v]=l[u]+1;L.push(v)}if(l[z]<0)break;
  let it=Array(n).fill(0);
  function F(u,c){if(u===z)return c;while(it[u]<E[u].length){let a=E[u][it[u]],[v,w,r]=a;if(w&&l[v]===l[u]+1){let b=F(v,Math.min(c,w));if(b){a[1]-=b;E[v][r][1]+=b;return b}}it[u]++}return 0;}
  for(let f;f=F(0,total);)sent+=f;
 }
 return [sent,total];
}
function testR(r) {
 let {left}=rawleft(7),res=[],m=7,k=(r-1)/2,scale=(k*(k+1))**(m+1);
 for(let P of left){
  let ar=[];
  for(let d of [0,1]){
   if(!(topology(P,0,d)&&topology(P,1,d^1)))continue;
   let E=[];for(let t=0;t<r;t++)for(let a=0;a<2;a++)E.push(...groupStates(r,P,t,a,a^d));
   let [f,tot]=groupflow(r,m,E,scale);ar.push([d,f,tot]);if(f===tot)break;
  }
  res.push([P,ar]);
 }
 return {r,passed:res.filter(([P,A])=>A.some(([d,f,t])=>f===t)).length,err:res.filter(([P,A])=>A.every(([d,f,t])=>f!==t))};
}

function seedcases(P,t){
 const r=3,m=P.length,n=(m+1)*r,U=Array.from({length:m+1},(_,i)=>i*r+t);
 const E=P.map((p,i)=>[r*(i+1)+t,n+r*(p+1)+t]),C=[];
 for(let i=0;i<m;i++)for(let j=0;j<r;j++)if(j!==t)C.push([r*i+j,r*(i+1)+j,n+r*(P[i]+1)+j]);
 function rim(h,p){
  let R=[[]];for(let i=0;i<=m;i++){
   let x=U[i],v=i===m?U[0]+n:U[i+1],e=[];for(let z=x;z<v;z++)e.push(z);
   let B=e.filter(z=>z%2===1-h),opts=i%2===p?[-1]:B;
   R=R.flatMap(A=>opts.map(q=>A.concat(e.filter(z=>z!==q).map(z=>[h*n+z%n,h*n+(z+1)%n]))));
  }return R;
 }
 function groups(L,R){
  let F=Array.from({length:2*n},(_,i)=>i);function find(i){while(F[i]!==i)i=F[i];return i;}
  for(let [a,b] of E.concat(L,R))F[find(b)]=find(a);
  let J=[...new Set(F.map((_,i)=>find(i)))];if(J.length===1)return null;
  if(J.length>3)throw Error("too many components");
  let G=Array.from({length:3},()=>[]);
  for(let [i,a,b] of C){let x=J.indexOf(find(a)),y=J.indexOf(find(b));if(x!==y)G[x+y-1].push(i);}
  G=G.filter(V=>V.length).sort((a,b)=>a[0]-b[0]);return {G,k:J.length-1,den:256,count:1};
 }
 let A=rim(0,0),B=rim(0,1),X=rim(1,0),Y=rim(1,1),G=[];
 let F=[A.map(l=>X.map(r=>groups(l,r))),A.map(l=>Y.map(r=>groups(l,r))),B.map(l=>X.map(r=>groups(l,r))),B.map(l=>Y.map(r=>groups(l,r)))];
 for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)for(let x=0;x<X.length;x++)for(let y=0;y<Y.length;y++)G.push([[F[0][i][x],F[3][j][y]].filter(Boolean),[F[1][i][y],F[2][j][x]].filter(Boolean)]);
 return G;
}

function verifyAdaptive(P,mods){
 const G=[0,1,2].flatMap(t=>seedcases(P,t)),start=P[0]===2?2:0,choice=G.map((_,i)=>((i>>8)===start?1:0)^Number(mods.includes(i)));
 if(G.length!==768||new Set(mods).size!==mods.length)throw Error('adaptive labels are not well formed');
 const S=new Map;
 G.forEach((p,i)=>{for(let v of p[choice[i]]){let k=v.k+':'+v.G.map(q=>q.join()).join(';');let old=S.get(k);if(old)old.count++;else S.set(k,{...v});}});
 let [a,b]=groupflow(3,7,[...S.values()],256);
 if(a!==b)throw Error('adaptive flow deficit '+(b-a));return b;
}
const hardP=[[2,1,0,6,5,4,3],[3,2,1,0,6,5,4]],masks=[
 [512,513,514,515,528,529,530,531,544,545,546,547,560,561,562,563],
 [51,55,59,63,115,119,123,127,179,183,187,191,243,247,251,255]
];
if(process.argv.includes('--negative')){
 verifyAdaptive(hardP[0],[]);
 process.exit(0);
}
for(let [m,want] of [[5,[116,4,0,0]],[7,[4319,667,8,0,46]]]){
 const s=certify(m);
 if(s.cnt.some((x,i)=>x!==want[i]))throw Error(JSON.stringify(s));
 console.log('Band coverage',m,JSON.stringify(s.cnt));
}
const rest=leftovers(7);
if(rest.old!==46||rest.extra!==2||rest.left!==44)throw Error(JSON.stringify(rest));
let {left:remaining}=rawleft(7);
for(let P of remaining)if(![0,1].some(d=>topology(P,0,d)&&topology(P,1,d^1)))throw Error('missing connected quotient');
const old=testR(3);
if(old.passed!==42||old.err.length!==2||old.err.some(([P],i)=>P.join()!==hardP[i].join()))throw Error(JSON.stringify(old));
const targets=hardP.map((P,i)=>verifyAdaptive(P,masks[i]));
console.log('PASS midpoint forests and adaptive width-three connector flows',targets.join(','));
