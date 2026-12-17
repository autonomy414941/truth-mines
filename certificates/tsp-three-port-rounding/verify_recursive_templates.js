
const Q=[0,3,2,1,4];
const pairs=[[[0,1,0,3]],[[3,4,1,4]]];
function permute(j,d){if(!d)return 0;let l=5**(d-1),a=Math.floor(j/l);return Q[a]*l+permute(j%l,d-1);}
function gen(from,d,a,out){
 if(!d)return;let l=5**(d-1);
 for(let i=0;i<5;i++)gen(from+i*l,d-1,a^(i&1),out);
 for(let [x,y,u,v] of pairs[a])out.push([from+(x+1)*l-1,from+y*l,from+(u+1)*l-1,from+v*l]);
}
function check(depth){
 let m=5**depth,P=Array.from({length:m},(_,i)=>permute(i,depth)),R=P.map((_,i)=>P.indexOf(i));
 let masks=Array(m).fill(0),counts=[];
 for(let a=0;a<2;a++){
  let F=Array.from({length:m+2},(_,i)=>i);
  function root(i){while(F[i]!==i){F[i]=F[F[i]];i=F[i];}return i;}
  const add=(x,y)=>F[root(x)]=root(y), L=[m,...Array.from({length:m},(_,i)=>i)],T=[m+1,...R];
  for(let A of [L,T])for(let i=0;i<=m;i++)if(i%2===a)add(A[i],A[(i+1)%(m+1)]);
  let E=[];gen(0,depth,a,E);counts.push(E.length);
  for(let [x,y,u,v] of E){
   if(y!==x+1||P[v]!==P[u]+1||(x-P[u])%2||(x+1)%2===a||(P[u]+1)%2===a)throw Error("invalid lifted arc");
   let X=root(x),Y=root(y),U=root(u),V=root(v);
   if(X===Y||!(X===U&&Y===V||X===V&&Y===U))throw Error("not an edge of the component forest");
   const nr=(b,side,h)=>{let A=h?T:L,i=(h?P[b]:b)+1;return A[(i+(side?m:1))%(m+1)];};
   if(x!==u&&(root(nr(x,0,1))!==X||root(nr(u,0,0))!==U))throw Error("unprotected start");
   if(y!==v&&(root(nr(y,1,1))!==Y||root(nr(v,1,0))!==V))throw Error("unprotected end");
   let S=new Map;for(let [b,h] of [[x,1],[u,1],[y,2],[v,2]])S.set(b,(S.get(b)??0)|h);
   for(let [b,h] of S){if(masks[b]&h)throw Error("half band used twice");masks[b]|=h;}
   add(x,y);
  }
  if(F.some((_,i)=>root(i)!==root(0)))throw Error("forest did not join");
 }
 if(counts[0]+counts[1]>=m||masks.every(x=>x===3))throw Error("no repair budget");
 return {depth,m,counts};
}

if(process.argv.includes('--negative')){
 pairs[1][0]=[3,4,0,1];
 check(1);
 process.exit(0);
}
for(let d=1;d<=4;d++){let q=check(d);if(q.counts.some(x=>x!==(q.m-1)/4))throw Error(JSON.stringify(q));console.log(q);}
console.log('PASS recursive midpoint templates');
