import fs from 'node:fs';
import assert from 'node:assert/strict';

const [a,b,out] = process.argv.slice(2);
let seed=+a;
const random=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;};
let T=Array.from({length:16},(_,k)=>Array.from({length:4},(_,c)=>2*c+((k>>c)&1)));
const colors=[0,0,1,1,2,2,3,3];
const key=a=>[...a].sort((x,y)=>x-y).join(',');
const sets=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),n-1).map(c=>[x,...c]));
for(let step=0;step<+b;step++){
  const E=new Map();
  for(const [i,t]of T.entries())for(const e of sets(t,2)){
    const h=key(e);(E.get(h)??E.set(h,[]).get(h)).push(i);
  }
  // Prefer cross edges of valence 4 to create a genuinely mixed refinement.
  const eligible=[...E.entries()].filter(([,on])=>on.length<=12);
  const [h,on]=eligible[random()%eligible.length], [u,v]=h.split(',').map(Number),X=colors.length,Y=X+1;
  colors.push(colors[v],colors[u]);
  const changed=new Set(on);
  const sub=on.flatMap(i=>{
    const f=T[i].filter(x=>x!==u&&x!==v);
    return [[u,X,...f],[X,Y,...f],[Y,v,...f]];
  });
  T=T.filter((_,i)=>!changed.has(i)).concat(sub).map(t=>t.sort((x,y)=>colors[x]-colors[y]));
}


const flipCount=+process.env.KEMPE_CROSS_FLIPS||0, flipTrace=[];
if(flipCount){
  const templates=[];
  for(let mask=1;mask<65535;mask++){
    const cells=Array.from({length:16},(_,i)=>i).filter(i=>(mask>>i)&1);
    if(cells.length<3||cells.length>11)continue;
    if(cells.every(i=>[0,1,2,3].every(j=>!((i>>j)&1)||((mask>>(i^(1<<j)))&1))))templates.push({mask,cells});
  }
  function find(template,root,G){
    const {mask,cells}=template,M=new Map([[0,root]]),stack=[0],val=Array.from({length:4},()=>[-1,-1]);
    for(const i of stack){
      const a=M.get(i),t=T[a];
      for(let j=0;j<4;j++){
        const b=(i>>j)&1,v=val[j][b];
        if(v>=0&&v!==t[j]||val[j][b^1]===t[j])return null;
        val[j][b]=t[j];
        const k=i^(1<<j);if(!((mask>>k)&1))continue;
        const u=G[a][j];
        if(M.has(k)&&M.get(k)!==u)return null;
        if(!M.has(k)){M.set(k,u);stack.push(k);}
      }
    }
    if(new Set(M.values()).size!==cells.length)return null;
    const patch=[...M.values()].map(i=>T[i]),used=new Set(patch.flat()), inside=new Set(M.values());
    for(const [i,t]of T.entries())if(!inside.has(i)){
      const I=t.filter(v=>used.has(v));
      if(I.length>1&&!patch.some(f=>I.every(v=>f.includes(v))))return null;
    }
    return {val,inside,mask,cells};
  }
  for(let step=0;step<flipCount;step++){
    const F=new Map(),G=T.map(()=>Array(4).fill(-1));
    for(const [i,t]of T.entries())for(let j=0;j<4;j++){
      const k=key(t.filter((_,l)=>l!==j));
      if(!F.has(k))F.set(k,[i,j]);
      else{const [a,b]=F.get(k);assert.equal(j,b);G[i][j]=a;G[a][b]=i;}
    }
    assert(G.every(t=>!t.includes(-1)));
    let P=null;
    outer:for(const root of T.map((_,i)=>[i,random()]).sort((a,b)=>a[1]-b[1]).map(x=>x[0])){
      const te=templates.map(z=>[z,random()]).sort((a,b)=>a[1]-b[1]).map(x=>x[0]);
      for(const template of te){P=find(template,root,G);if(P)break outer;}
    }
    if(!P)break;
    const after=[];
    for(let c=0;c<16;c++)if(!((P.mask>>c)&1)){
      after.push([0,1,2,3].map(j=>{
        const b=(c>>j)&1;
        if(P.val[j][b]<0){P.val[j][b]=colors.length;colors.push(j);}
        return P.val[j][b];
      }));
    }
    T=T.filter((_,i)=>!P.inside.has(i)).concat(after);
    assert.equal(new Set(T.map(key)).size,T.length);
    flipTrace.push(P.cells.length);
  }
}
const n=T.length, F=new Map(), G=T.map(()=>Array(4).fill(-1)), E=[];
for(const [i,t]of T.entries()){
  assert(t.every((v,c)=>colors[v]===c));
  for(let c=0;c<4;c++){
    const f=key(t.filter((_,j)=>j!==c));(F.get(f)??F.set(f,[]).get(f)).push([i,c]);
  }
}
for(const L of F.values()){
  assert.equal(L.length,2);
  const [[i,c],[j,d]]=L;assert.equal(c,d);
  const e=E.length;
  E.push({i,j,c});G[i][c]=e;G[j][c]=e;
}
const oldStars=partition(T);
function partition(U){
  const byLabel=new Map();
  for(const [i,t]of U.entries())for(const v of t)
    (byLabel.get(v)??byLabel.set(v,[]).get(v)).push(i);
  return [...byLabel.values()].map(s=>s.join(',')).sort().join('|');
}
function reconstruct(C){
  const P=Array.from({length:4*n},(_,i)=>i);
  const root=x=>P[x]===x?x:(P[x]=root(P[x]));
  for(const [k,{i,j}]of E.entries())for(let c=0;c<4;c++)if(c!==C[k])P[root(4*i+c)]=root(4*j+c);
  const U=T.map((_,i)=>[0,1,2,3].map(c=>root(4*i+c)));
  if(new Set(U.map(key)).size!==n)return {reason:'duplicateFacet'};
  const V=new Map();
  for(const [i,t]of U.entries())for(let c=0;c<4;c++){
    const f=key(t.filter((_,j)=>j!==c));(V.get(f)??V.set(f,[]).get(f)).push([i,c]);
  }
  for(const L of V.values()){
    if(L.length!==2)return {reason:'ridgeMultiplicity'};
    const [[i,c],[j,d]]=L;
    if(c!==d||!G[i].some(e=>C[e]===c&&(E[e].i===j||E[e].j===j)))return {reason:'wrongDual'};
  }
  if(partition(U)===oldStars)return {reason:'sameMarked'};
  return {reason:'differentMarked',U};
}
const base=E.map(e=>e.c),h=Counter();
function Counter(){return {duplicateFacet:0,ridgeMultiplicity:0,wrongDual:0,sameMarked:0,differentMarked:0};}
const survivor=[];
for(let c=0;c<4;c++)for(let d=c+1;d<4;d++){
  const seen=new Set();
  for(let i=0;i<n;i++)if(!seen.has(i)){
    const W=[i],cycle=new Set();seen.add(i);
    for(const j of W)for(const p of [c,d]){
      const e=G[j][p],{i:u,j:v}=E[e],k=u===j?v:u;
      cycle.add(e);if(!seen.has(k)){W.push(k);seen.add(k);}
    }
    const C=base.map((x,k)=>cycle.has(k)?(x===c?d:c):x);
    const r=reconstruct(C);h[r.reason]++;
    if(r.U)survivor.push({colors:[c,d],cycle:W,U:r.U});
  }
}
function exchange(C,start,c,d){
  const W=[start],seen=new Set(W),which=new Set();
  for(const j of W)for(const e of G[j])if(C[e]===c||C[e]===d){
    const {i:u,j:v}=E[e],k=u===j?v:u;
    which.add(e);if(!seen.has(k)){seen.add(k);W.push(k);}
  }
  return C.map((v,i)=>which.has(i)?(v===c?d:c):v);
}
const tries=+process.env.KEMPE_WALK_TRIALS||0, randomCounts=Counter();
const seen=new Set([base.join('')]);
for(let trial=0;trial<tries;trial++){
  const steps=2+random()%7,moves=[];
  let C=base;
  for(let j=0;j<steps;j++){
    const start=random()%n,c=random()%4,d=(c+1+random()%3)%4;
    C=exchange(C,start,c,d);moves.push({start,c,d});
  }
  const hash=C.join('');
  if(seen.has(hash))continue;seen.add(hash);
  const r=reconstruct(C);randomCounts[r.reason]++;
  if(r.U){survivor.push({moves,U:r.U});if(survivor.length>=12)break;}
}
let regionReport=null;
if(process.env.KEMPE_FIXED_COLOR!==undefined){
  const fixed=+process.env.KEMPE_FIXED_COLOR;
  const other=[0,1,2,3].filter(c=>c!==fixed);
  const I=new Map();
  const R=T.map(t=>{const u=t[fixed];if(!I.has(u))I.set(u,I.size);return I.get(u);});
  const interfaces=new Map();
  for(const {i,j,c}of E)if(c===fixed){
    const a=R[i],b=R[j],k=key([a,b]);
    assert(a!==b);
    if(!interfaces.has(k))interfaces.set(k,{a,b,F:[]});
    interfaces.get(k).F.push(T[i].filter((_,v)=>v!==fixed));
  }
  const P=Array.from({length:3*I.size},(_,i)=>i);
  const root=x=>P[x]===x?x:(P[x]=root(P[x]));
  const union=(a,b)=>{P[root(a)]=root(b);};
  for(const {a,b,F}of interfaces.values())for(const [i,f]of F.entries())for(const g of F.slice(i+1)){
    const common=f.filter(v=>g.includes(v)).map(v=>colors[v]);
    const color=common.length===1?common[0]:common.length===2?other.find(c=>!common.includes(c)):null;
    if(color!==null){const j=other.indexOf(color);union(3*a+j,3*b+j);}
  }
  const adj=new Map();
  for(let i=0;i<I.size;i++)for(let a=0;a<3;a++)for(let b=a+1;b<3;b++){
    const u=root(3*i+a),v=root(3*i+b);
    assert(u!==v);
    for(const [x,y]of [[u,v],[v,u]])(adj.get(x)??adj.set(x,new Set()).get(x)).add(y);
  }
  const counts=Counter(), cap=+process.env.KEMPE_RESIDUE_CAP||8000;
  let nodes=0,completions=0, truncated=false,stopped=false;
  function visit(Q){
    if(stopped||truncated)return;
    if(++nodes>cap){truncated=true;return;}
    let best=null,available=null,min=4;
    for(const [x,A]of adj)if(!Q.has(x)){
      const used=new Set([...A].map(v=>Q.get(v)));
      const J=other.filter(c=>!used.has(c));
      if(!J.length)return;
      if(J.length<min){best=x;available=J;min=J.length;}
    }
    if(best===null){
      completions++;
      const C=E.map(({i,c})=>c===fixed?c:Q.get(root(3*R[i]+other.indexOf(c))));
      const r=reconstruct(C);counts[r.reason]++;
      if(r.U){survivor.push({fixed,U:r.U});stopped=true;}
      return;
    }
    for(const c of available){Q.set(best,c);visit(Q);Q.delete(best);}
  }
  visit(new Map(other.map((c,i)=>[root(i),c])));
  regionReport={fixed,regions:I.size,interfaces:interfaces.size,variables:adj.size,nodes,completions,truncated,stopped,counts};
}
let exactReport=null;
if(process.env.KEMPE_EXACT_CAP){
  const U=E.map((_,i)=>i),rep=i=>U[i]===i?i:(U[i]=rep(U[i]));
  const bind=(a,b)=>{U[rep(a)]=rep(b);};
  const links=G.map((row,i)=>new Map(row.map(e=>{
    const {i:a,j:b}=E[e];return [a===i?b:a,e];
  })));
  let squares=0;
  for(const [u,row]of links.entries())for(const [v,e0]of row)if(v>u)
    for(const [x,e1]of links[v])if(x>u&&x!==u)
      for(const [w,e2]of links[x])if(w>v&&w!==v&&links[w].has(u)){
        assert(!links[u].has(x)&&!links[v].has(w));
        const e3=links[w].get(u);bind(e0,e2);bind(e1,e3);squares++;
      }
  const names=new Map(), idx=E.map((_,i)=>{
    const a=rep(i);if(!names.has(a))names.set(a,names.size);return names.get(a);
  });
  const ports=G.map(row=>row.map(e=>idx[e]));
  assert(ports.every(row=>new Set(row).size===4));
  const adjacency=Array.from({length:names.size},()=>new Set());
  for(const row of ports)for(const e of row)for(const f of row)if(e!==f)adjacency[e].add(f);
  const groupEdges=Array.from({length:names.size},()=>[]);
  for(const [i,k]of idx.entries())groupEdges[k].push(i);
  const pop=m=>((m&1)!==0)+((m&2)!==0)+((m&4)!==0)+((m&8)!==0);
  let nodes=0,completions=0,truncated=false,stopped=false;
  const counts=Counter(),cap=+process.env.KEMPE_EXACT_CAP;
  function reduce(A){
    for(let changed=true;changed;){
      changed=false;
      const set=(i,m)=>{if(m!==A[i]){A[i]=m;changed=true;}return m!==0;};
      for(const [j,A0]of A.entries())if(pop(A0)===1)
        for(const k of adjacency[j])if(!set(k,A[k]&~A0))return false;
      const colorRoots=[];
      for(let c=0;c<4;c++){
        const bit=1<<c, P=T.map((_,i)=>i),root=x=>P[x]===x?x:(P[x]=root(P[x]));
        for(const [k,f]of E.entries())if(!(A[idx[k]]&bit))P[root(f.i)]=root(f.j);
        const rho=P.map((_,i)=>root(i));colorRoots.push(rho);
        for(const [k,f]of E.entries())if(rho[f.i]===rho[f.j]&&!set(idx[k],A[idx[k]]&~bit))return false;
      }
      for(let c=0;c<4;c++){
        const tuple=new Map(),bit=1<<c;
        for(let v=0;v<n;v++){
          const h=colorRoots.filter((_,j)=>j!==c).map(R=>R[v]).join(',');
          if(tuple.has(h)){
            const u=tuple.get(h),e=links[u].get(v);
            if(e===undefined||!set(idx[e],A[idx[e]]&bit))return false;
          }else tuple.set(h,v);
        }
      }
    }
    return true;
  }
  function search(A){
    if(stopped||truncated)return;
    if(++nodes>cap){truncated=true;return;}
    if(!reduce(A))return;
    let j=-1;
    for(const [i,a]of A.entries())if(pop(a)>1&&(j<0||pop(a)<pop(A[j])||
       (pop(a)===pop(A[j])&&groupEdges[i].length>groupEdges[j].length)))j=i;
    if(j<0){
      completions++;
      const C=idx.map(i=>31-Math.clz32(A[i]));
      const r=reconstruct(C);counts[r.reason]++;
      if(r.U){survivor.push({exact:true,U:r.U});stopped=true;}
      return;
    }
    for(let c=0;c<4;c++)if(A[j]&(1<<c)){
      const B=A.slice();B[j]=1<<c;search(B);
    }
  }
  const initial=Array(names.size).fill(15);
  for(const [c,i]of ports[0].entries())initial[i]=1<<c;
  search(initial);
  exactReport={squares,variables:names.size,nodes,completions,truncated,stopped,counts};
}
if(out)fs.writeFileSync(out,JSON.stringify({T,survivor})+'\n');
console.log(JSON.stringify({facets:n,vertices:colors.length,result:h,trialDistinct:seen.size-1,randomCounts,regionReport,exactReport,flipTrace}));
