// Search the cyclic 4-polytope boundaries C(n,4) for an actual singular
// minimum-cardinality extension of the small-bond surface theorem.
const S=[[0,1,2],[0,1,3],[0,1,4],[0,1,5],[0,2,3],[0,4,5],[1,2,4],[1,3,5],[2,3,4],[3,4,5]];
const key=a=>[...a].sort((x,y)=>x-y).join(',');
const sets=(a,k)=>k===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),k-1).map(b=>[x,...b]));
for(let n=6;n<=12;n++){
  const V=Array.from({length:n},(_,i)=>i),G=V.map(i=>[i,(i+1)%n]),TM=new Map();
  for(const [i,e]of G.entries())for(const f of G.slice(i+1)){const t=[...e,...f];if(new Set(t).size===4)TM.set(key(t),t);}
  const T=[...TM.values()],F=new Map(),adj=T.map(()=>[]);
  for(const [i,t]of T.entries())for(const f of sets(t,3)){
    const h=key(f);(F.get(h)??F.set(h,[]).get(h)).push(i);
  }
  if([...F.values()].some(a=>a.length!==2))throw Error('bad cyclic facets');
  for(const [f,[a,b]]of F){adj[a].push([b,f]);adj[b].push([a,f]);}
  const noMissing=sets(V,4).every(t=>TM.has(key(t))||!sets(t,3).every(f=>F.has(key(f))));
  function inspect(p){
    if(p.length===6){
      const fs=S.map(f=>f.map(i=>p[i])),C=new Set(fs.map(key));
      if(![...C].every(f=>F.has(f)))return null;
      const a=[0],A=new Set(a);
      for(const i of a)for(const [j,f]of adj[i])if(!C.has(f)&&!A.has(j)){A.add(j);a.push(j);}
      if(![...C].every(f=>F.get(f).filter(i=>A.has(i)).length===1))return null;
      const b=[T.findIndex((_,i)=>!A.has(i))],B=new Set(b);
      for(const i of b)for(const [j,f]of adj[i])if(!C.has(f)&&!B.has(j)){B.add(j);b.push(j);}
      if(B.size+A.size!==T.length)return null;
      const repair=[];
      for(const [i,row]of adj.entries())if(row.filter(([,f])=>C.has(f)).length===3){
        const H=new Set(A);if(!H.delete(i))H.add(i);
        const C8=[...F.entries()].filter(([,on])=>on.filter(j=>H.has(j)).length===1).map(([f])=>f);
        if(C8.length!==8)throw Error('wrong repaired bond count');
        const ec=new Map();
        for(const f of C8)for(const e of sets(f.split(',').map(Number),2)){
          const k=key(e);ec.set(k,(ec.get(k)??0)+1);
        }
        if([...ec.values()].some(n=>n!==2))throw Error('repaired support not spherical');
        repair.push({facet:T[i],sizes:[H.size,T.length-H.size],faces:C8});
      }
      return {n,facets:T.length,prime:noMissing,sides:[A.size,B.size],markedSides:[a.map(i=>T[i]),b.map(i=>T[i])],faces:fs,p,repair};
    }
    for(const v of V)if(!p.includes(v)){
      const a=[...p,v];
      if(!S.every(f=>f.some(i=>i>=a.length)||F.has(key(f.map(i=>a[i])))))continue;
      const r=inspect(a);if(r)return r;
    }
    return null;
  }
  const result=inspect([]);
  console.log(JSON.stringify(result??{n,facets:T.length,prime:noMissing,found:false}));
  if(result&&noMissing)break;
}
