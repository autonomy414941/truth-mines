import assert from 'node:assert/strict';
const d=(a,b)=>a.filter(x=>b.includes(x)).length;
const key=t=>[...t].sort((a,b)=>a-b).join(',');
const tally={true:0,zero:0,annulus:0,mobius:0};
function linkGraph(L){
  const M=new Map();for(const [a,b] of L){
    (M.get(a)??M.set(a,[]).get(a)).push(b);
    (M.get(b)??M.set(b,[]).get(b)).push(a);
  }
  return M;
}
function components(M){
  const seen=new Set(),out=[];for(const a of M.keys()) if(!seen.has(a)){
    const q=[a];seen.add(a);for(const b of q)for(const c of M.get(b))
      if(!seen.has(c)){seen.add(c);q.push(c);}
    out.push(q.length);
  }return out.sort((a,b)=>a-b);
}
function visit(S,n){
  if(S.length===6){
    const common=S[0].filter(x=>S.every(f=>f.includes(x)));
    if(common.length===2){tally.true++;return;}
    if(common.length===0){
      assert.equal(n,6);
      const M=linkGraph(S.map(t=>Array.from({length:n},(_,i)=>i).filter(x=>!t.includes(x))));
      assert.deepEqual(components(M),[6]);
      assert([...M.values()].every(a=>a.length===2));tally.zero++;return;
    }
    assert.equal(common.length,1);assert.equal(n,7);
    const L=S.map(t=>t.filter(x=>x!==common[0])),U=[...new Set(L.flat())];
    const E=new Map();for(const t of L)for(const [i] of t.entries()){
      const e=key(t.filter((_,j)=>i!==j));E.set(e,(E.get(e)??0)+1);
    }
    assert.equal(E.size,12);assert.equal(U.length,6);
    for(const x of U){
      const M=linkGraph(L.filter(t=>t.includes(x)).map(t=>t.filter(y=>y!==x)));
      assert.equal(components(M).length,1);
      assert([...M.values()].every(a=>a.length<=2));
      assert.equal([...M.values()].filter(a=>a.length===1).length,2);
    }
    const B=linkGraph([...E].filter(([,q])=>q===1).map(([e])=>e.split(',').map(Number)));
    const type=components(B).join(',');
    assert([...B.values()].every(a=>a.length===2));
    assert(type==='3,3'||type==='6');
    if(type==='3,3'){
      const H=new Set(),q=[B.keys().next().value];H.add(q[0]);
      for(const x of q)for(const y of B.get(x))if(!H.has(y)){q.push(y);H.add(y);}
      const word=L.map(t=>{
        const e=t.map((_,i)=>t.filter((_,j)=>i!==j)).filter(f=>E.get(key(f))===1);
        assert.equal(e.length,1);return Number(H.has(e[0][0]));
      });
      assert(word.every((x,i)=>word[(i+1)%6]!==x||word[(i+2)%6]!==x));
    }
    tally[type==='3,3'?'annulus':'mobius']++;return;
  }
  const last=S[S.length-1];
  for(const v of last)for(let x=0;x<=n;x++)if(!last.includes(x)){
    const a=last.filter(y=>y!==v).concat(x);
    if(S.every((t,i)=>i===S.length-1||(S.length===5&&i===0?d(a,t)===3:d(a,t)<=2)))
      visit(S.concat([a]),n+Number(x===n));
  }
}
visit([[0,1,2,3]],4);
assert.deepEqual(tally,{true:12,zero:24,annulus:168,mobius:192});

// Realize an annular false positive for the inexpensive graph tests:
// complement connected, every outside tetrahedron touches <=1 cycle tet.
const ring=Array.from({length:6},(_,i)=>[i,(i+1)%6,(i+2)%6]);
const sphere=ring.concat([[0,2,8],[2,4,8],[4,0,8],[1,3,9],[3,5,9],[5,1,9]]);
const K=sphere.map(t=>[6,...t]).concat(sphere.map(t=>[7,...t]));
const G=K.map((t,i)=>K.flatMap((s,j)=>i!==j&&d(t,s)===3?[j]:[]));
assert(G.every(a=>a.length===4));
for(let i=0;i<6;i++)assert.deepEqual(G[i].filter(x=>x<6).sort(),[(i+5)%6,(i+1)%6].sort());
assert(G.slice(6).every(a=>a.filter(x=>x<6).length<=1));
assert.deepEqual(components(new Map(G.flatMap((a,i)=>i<6?[]:[[i,a.filter(x=>x>=6)]]))),[18]);
console.log(JSON.stringify({tally,falsePositiveTets:K.length}));

const edgeCycle=(n,base)=>Array.from({length:n},(_,i)=>[base+i,base+(i+1)%n]);
const trueT=edgeCycle(4,10).flatMap(e=>edgeCycle(6,0).map(f=>[...e,...f]));
const graph=T=>{
  const G=T.map(()=>[]),P=new Map();
  for(let i=0;i<T.length;i++) for(let j=0;j<4;j++){
    const face=key(T[i].filter((_,k)=>j!==k));
    if(P.has(face)){const k=P.get(face);G[i].push(k);G[k].push(i);}
    else P.set(face,i);
  }
  return G;
};
assert(graph(trueT).slice(6).every(a=>a.filter(x=>x<6).length<=1));
function refine(T){
  let v=Math.max(...T.flat())+1;
  return T.slice(0,6).concat(T.slice(6).flatMap(t=>{
    const u=v++;return t.map((_,i)=>[u,...t.filter((_,j)=>i!==j)]);
  }));
}
function isolatedNeighborhood(T,d){
  const core=T.slice(0,6);
  const F=new Map();
  for(let i=6;i<T.length;i++)for(const [j] of T[i].entries()){
    const f=key(T[i].filter((_,k)=>j!==k));
    (F.get(f)??F.set(f,[]).get(f)).push(i);
  }
  const ports=core.flatMap(t=>t.map((_,j)=>key(t.filter((_,k)=>j!==k))))
    .filter(f=>F.has(f)).map(f=>F.get(f)[0]);
  assert.equal(new Set(ports).size,12);
  // Distinct old outside tetrahedra are already verified. Reach only
  // one chamber fragment per port until the first other boundary face.
  const g=graph(T),r=2**d-1;
  const seen=new Set([0,1,2,3,4,5]);
  const sizes=[];
  for(const p of ports){
    const q=[p],M=new Map([[p,0]]);assert(!seen.has(p));seen.add(p);
    for(const a of q)if(M.get(a)+1<r)for(const b of g[a])if(b>=6&&!M.has(b)){
      assert(!seen.has(b));seen.add(b);M.set(b,M.get(a)+1);q.push(b);
    }
    sizes.push(q.length);
  }
  assert.equal(new Set(sizes).size,1);
  return sizes[0];
}
let a=trueT,b=K;
for(let i=1;i<=4;i++){
  a=refine(a);b=refine(b);
  assert.equal(isolatedNeighborhood(a,i),isolatedNeighborhood(b,i));
}
const {possibleAnnularStar}=await import('./six-port-obstruction.mjs');
const C=Array.from({length:6},(_,i)=>i);
assert.equal(possibleAnnularStar(graph(trueT),C).possible,false);
assert.equal(possibleAnnularStar(graph(K),C).possible,true);
assert.equal(possibleAnnularStar(graph(trueT),C,0).possible,null);
for(let n=7;n<=15;n++){
  const E=edgeCycle(n,0);
  const C=E.map((_,i)=>[i,(i+1)%n,(i+2)%n,(i+3)%n]);
  const ids=new Set(C.map(key));
  const all=E.flatMap((e,i)=>E.slice(i+1).filter(f=>e.every(x=>!f.includes(x))).map(f=>e.concat(f)));
  assert(all.filter(x=>ids.has(key(x))).length===n);
  assert(!C[0].some(x=>C.every(t=>t.includes(x))));
  const X=C.concat(all.filter(x=>!ids.has(key(x)))),G=graph(X);
  assert(G.every(N=>N.length===4));
  for(let i=0;i<n;i++)assert.deepEqual(G[i].filter(x=>x<n).sort((a,b)=>a-b),[(i+n-1)%n,(i+1)%n].sort((a,b)=>a-b));
  assert.deepEqual(components(new Map(G.flatMap((a,i)=>i<n?[]:[[i,a.filter(x=>x>=n)]]))),[X.length-n]);
}

function primeRefine(T){
  const F=new Map();
  for(const [i,t] of T.entries())for(const face of t.map((_,j)=>t.filter((_,h)=>j!==h))){
    const f=key(face);(F.get(f)??F.set(f,[]).get(f)).push(i);
  }
  const core=T.slice(0,6), base=Math.max(...T.flat())+1;
  const out=core.slice();
  for(const [face,[i,j]] of F){
    if(i<6&&j<6)continue;
    const a=verticesFromKey(face);
    if(i<6||j<6){out.push([...a,base+Math.max(i,j)]);continue;}
    for(const [h] of a.entries())out.push([base+i,base+j,...a.filter((_,k)=>k!==h)]);
  }
  return out;
}
const verticesFromKey=f=>f.split(',').map(Number);
for(let T of [trueT,K]){
  for(let level=1;level<=2;level++){
    T=primeRefine(T);
    const G=graph(T),faces=new Set(),present=new Set(T.map(key)),neigh=new Map();
    assert(G.every(N=>N.length===4));
    for(const t of T)for(const [i,v] of t.entries()){
      faces.add(key(t.filter((_,j)=>i!==j)));
      for(const w of t)if(v<w)(neigh.get(v)??neigh.set(v,new Set()).get(v)).add(w);
    }
    for(const [v,N] of neigh){const V=[...N];for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++)
      for(let h=j+1;h<V.length;h++){
        const a=[v,V[i],V[j],V[h]];
        if(a.every((_,i)=>faces.has(key(a.filter((_,j)=>i!==j)))))assert(present.has(key(a)));
      }}
  }
}

function bipyramidCounts(T){
  const present=new Set(T.map(key)),F=new Set(),E=new Map();
  for(const t of T)for(const [i,v] of t.entries()){
    F.add(key(t.filter((_,j)=>i!==j)));
    for(const w of t)if(v!==w)(E.get(v)??E.set(v,new Set()).get(v)).add(w);
  }
  const U=[...E.keys()];let two=0,three=0,other=0;
  for(const [i,u] of U.entries())for(const v of U.slice(i+1)){
    const N=[...E.get(u)].filter(w=>E.get(v).has(w));
    for(const [j,a] of N.entries())for(const [h,b] of N.entries())if(j<h)
      for(const c of N.slice(h+1)){
        const rim=[[a,b],[b,c],[c,a]];
        if(!rim.every(e=>F.has(key([u,...e]))&&F.has(key([v,...e]))))continue;
        if([u,v].every(w=>present.has(key([w,a,b,c]))))two++;
        else if(rim.every(e=>present.has(key([u,v,...e]))))three++;
        else other++;
      }
  }
  return {two,three,other};
}
for(let T of [trueT,K]){
  assert.deepEqual(bipyramidCounts(T.slice(0,6)),{two:6,three:0,other:0});
  for(let i=1;i<=3;i++){
    assert.equal(bipyramidCounts(primeRefine(T)).other,0);
    T=refine(T);
  }
}
