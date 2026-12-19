// Enumerates oriented tetrahedral fillings of the geometric cube on its
// eight corner vertices, and tests whether their bare dual-port structure
// can exchange an adjacent pair of square face groups with an opposite pair.
import assert from 'node:assert/strict';
const V=Array.from({length:8},(_,v)=>[v&1,(v>>1)&1,(v>>2)&1]);
const sets=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),n-1).map(b=>[x,...b]));
const ids=V.map((_,i)=>i),key=a=>[...a].sort((a,b)=>a-b).join(',');
const F=sets(ids,3),Fid=new Map(F.map((f,i)=>[key(f),i]));
const vol=(a,b,c,d)=>{
  const [x,y,z]=V[a],p=V[b].map((v,i)=>v-[x,y,z][i]),q=V[c].map((v,i)=>v-[x,y,z][i]),r=V[d].map((v,i)=>v-[x,y,z][i]);
  return p[0]*(q[1]*r[2]-q[2]*r[1])-p[1]*(q[0]*r[2]-q[2]*r[0])+p[2]*(q[0]*r[1]-q[1]*r[0]);
};
const boundary=new Map(),S=Array.from({length:6},(_,i)=>{
  const k=i>>1,b=i&1,[a,c]=[0,1,2].filter(v=>v!==k);
  const q=[[0,0],[1,0],[1,1],[0,1]].map(([u,v])=>{
    const p=[];p[k]=b;p[a]=u;p[c]=v;return ids.find(w=>V[w].every((z,i)=>z===p[i]));
  });
  for(const f of sets(q,3))boundary.set(Fid.get(key(f)),i);
  return q;
});
const side=(f,x)=>2*f+(vol(...F[f],x)>0?1:0);
const abstract=+process.env.CUBE_ABSTRACT_CAP||0;
const T=sets(ids,4).flatMap(t=>{
  if(abstract)return [0,1].map(s=>({t,v:1,F:sets(t,3).map(a=>{ const i=Fid.get(key(a)),j=t.findIndex(x=>!a.includes(x));return 2*i+(s^(j&1)^1);})}));
  const v=Math.abs(vol(...t));if(!v)return [];
  return [{t,v,F:sets(t,3).map(a=>{const i=Fid.get(key(a));return side(i,t.find(x=>!a.includes(x)));})}];
});
let count=0,nodes=0,hits=0;const bySize={},examples=[],gadgets=[];
for(let mask=0;mask<64;mask++){
  const req=S.flatMap((q,i)=>{
    const a=(mask>>i)&1,p=q.slice(a).concat(q.slice(0,a));
    return [[p[0],p[1],p[2]],[p[0],p[2],p[3]]].map(t=>side(Fid.get(key(t)),ids.find(v=> V[v][i>>1] !== (i&1))));
  });
  const allowed=new Set(req), boundaryHere=abstract?new Set(req.map(f=>f>>1)):new Set(boundary.keys());
  const options=new Map(F.flatMap((_,i)=>[2*i,2*i+1]).map(a=>[a,[]]));
  for(const [i,t]of T.entries())if(t.F.every(f=>!boundaryHere.has(f>>1)||allowed.has(f)))
    for(const f of t.F)options.get(f).push(i);
  const completed=new Set();
  function assign(A,need,p,v){
    nodes++;
    if(!need.size){
      if(!abstract&&v!==6)return;
      if(abstract){
        const edges=new Set(p.flatMap(i=>sets(T[i].t,2).map(key)));
        if(edges.size!==p.length+13)return; // Euler characteristic of a ball
      }
      const h=key(p);
      if(completed.has(h))return;
      completed.add(h);count++;bySize[p.length]=(bySize[p.length]??0)+1;
      gadgets.push(gadget(p,req));
      return;
    }
    const bound=abstract||6;
    if(v>=bound)return;
    const f=[...need].reduce((a,b)=>options.get(a).length<=options.get(b).length?a:b);
    for(const i of options.get(f)){
      const t=T[i];
      if(v+t.v>bound||(abstract&&p.some(j=>Math.floor(j/2)===Math.floor(i/2)))||t.F.some(x=>A.has(x)))continue;
      const N=new Set(need),B=new Set(A);
      for(const x of t.F){
        B.add(x);
        if(!N.delete(x)&&!boundaryHere.has(x>>1))N.add(x^1);
      }
      assign(B,N,[...p,i],v+t.v);
    }
  }
  assign(new Set(),new Set(req),[],0);
}
function gadget(P,req){
  const owner=new Map(),n=P.length,A=P.map(()=>Array(n).fill(false));
  for(const [i,k]of P.entries())for(const f of T[k].F)owner.set(f,i);
  for(const [f,i]of owner)if(owner.has(f^1))A[i][owner.get(f^1)]=true;
  const groups=Array.from({length:6},(_,i)=>req.filter(f=>boundary.get(f>>1)===i).map(f=>owner.get(f)));
  assert(groups.every(g=>g.length===2&&g.every(i=>i!==undefined)));
  return {P,A,groups};
}
function inspect(one,two){
  const {P,A,groups}=one,n=P.length;
  const {P:Q,A:B,groups:G}=two;
  if(Q.length!==n)return;
  // Fix two opposite face groups and seek images that are adjacent. The
  // remaining four face groups can permute arbitrarily.
  function visit(p,used){
    if(p.length===n){
      const codes=G.map(g=>key(g));
      const mapped=groups.map(g=>key(g.map(i=>p[i])));
      if(codes.slice().sort().join('|')!==mapped.slice().sort().join('|'))return;
      for(let i=0;i<6;i+=2)for(let j=0;j<6;j++)for(let k=0;k<6;k++)
        if(j!==k&&(j>>1)!==(k>>1)&&codes[j]===mapped[i]&&codes[k]===mapped[i+1]){
          hits++;if(examples.length<3)examples.push({P:P.map(i=>T[i].t),Q:Q.map(i=>T[i].t),groups,G,p,i,j,k});return true;
        }
      return;
    }
    const l=p.length;
    for(let u=0;u<n;u++)if(!(used>>u&1)&&p.every((v,j)=>A[l][j]===B[u][v]))
      if(visit([...p,u],used|(1<<u)))return true;
  }
  visit([],0);
}
const by=new Map();
for(const one of gadgets){
  const k=one.A.map(a=>a.filter(Boolean).length).sort((a,b)=>a-b).join(',');
  (by.get(k)??by.set(k,[]).get(k)).push(one);
}
for(const G of by.values())for(const one of G)for(const two of G)inspect(one,two);
console.log(JSON.stringify({abstractCap:abstract,states:nodes,fillings:count,bySize,oppositeToAdjacent:hits,examples}));
