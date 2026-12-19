import assert from 'node:assert/strict';
const d=(a,b)=>a.filter(x=>b.includes(x)).length;
const K=t=>[...t].sort((a,b)=>a-b).join(',');
const C=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>C(a.slice(i+1),n-1).map(t=>[x,...t]));
const port=(i,j)=>j<i?j:j-1;
const A=[[0,1,2,3],[0,1,3,4],[0,1,4,2]];
const counts=[];
for(const k of [1,2,3,4]){
  let count=0;
  function visit(groups,n){
    const g=groups.length;
    if(g===4){
      const U=groups.flat(),common=U[0].filter(x=>U.every(t=>t.includes(x)));
      assert.equal(common.length,1);assert.equal(n,5+k);
      const H=U.map(t=>t.filter(v=>v!==common[0]));
      const byEdge=new Map();
      for(const t of H)for(const e of C(t,2)){
        const s=K(e);byEdge.set(s,(byEdge.get(s)??0)+1);
      }
      assert([...byEdge.values()].every(q=>q===2));
      // Ears of a one-level stacked tetrahedron have disjoint roles.
      const freq=new Map();
      for(const t of H)for(const v of t)freq.set(v,(freq.get(v)??0)+1);
      const ears=[...freq].filter(([,f])=>f===3).map(([v])=>v);
      // For k=1 the fourth original vertex also has degree 3.
      if(k>=2)assert.equal(ears.length,k);
      count++;return;
    }
    const q=groups[0][port(0,g)];
    for(const omitted of q)for(let x=0;x<=n;x++)if(!q.includes(x)){
      const B=q.filter(y=>y!==omitted).concat(x), N=n+Number(x===n);
      const good=(t,j)=>groups.every((H,i)=>H.every((h,l)=>
        j===(g<k?port(g,i):0)&&l===(i<k?port(i,g):0)?d(t,h)===3:d(t,h)<=2));
      if(!good(B,0))continue;
      if(g>=k){visit(groups.concat([[B]]),N);continue;}
      for(const e of C(B,2)){
        const a=B.filter(y=>!e.includes(y));
        for(let z=0;z<=N;z++)if(!B.includes(z))for(let s=0;s<2;s++){
          const D=[B,[...e,a[s],z],[...e,a[1-s],z]];
          if(good(D[1],1)&&good(D[2],2))visit(groups.concat([D]),N+Number(z===N));
        }
      }
    }
  }
  visit([A],5);
  assert.equal(count,2);counts.push(count);
}
console.log({normalizedExpansions:counts});
