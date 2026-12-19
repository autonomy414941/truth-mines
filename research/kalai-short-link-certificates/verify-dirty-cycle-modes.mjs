// Whole-graph sufficient test for reconstruction of a known mod-two homology 3-sphere.
// Uses dirty partner cycles and exclusive long-face tag constraints.
import fs from 'node:fs';
import {possibleAnnularStar} from './six-port-obstruction.mjs';
import {pathToFileURL} from 'node:url';
export const check = function dirtyCycleModes(facets, targetH2Zero=false){
  const key=t=>t.slice().sort((a,b)=>a-b).join(',');
  const edge=(a,b)=>a<b?[a,b]:[b,a];
  const edgePairs=t=>t.flatMap((v,i)=>t.slice(i+1).map(w=>key([v,w])));
  const edges=new Map(), ridges=new Map(), incident=new Map();
  for(const [i,t] of facets.entries()){
    if(t.length!==4||new Set(t).size!==4)throw Error('not a simplicial facet');
    for(const e of edgePairs(t))edges.set(e,(edges.get(e)??0)+1);
    for(let j=0;j<4;++j){const f=key(t.filter((_,k)=>k!==j));ridges.set(f,(ridges.get(f)??0)+1);(incident.get(f)??incident.set(f,[]).get(f)).push(i);}
  }
  if([...ridges.values()].some(n=>n!==2))throw Error('not a closed pseudomanifold');
  const fixedSix=new Set();
  if(targetH2Zero&&process.env.MARKED_SIX_PORT){
    const G=facets.map(()=>[]), star=new Map();
    for(const [a,b]of incident.values()){G[a].push(b);G[b].push(a);}
    for(const [i,t]of facets.entries())for(const e of edgePairs(t))if(edges.get(e)===6)
      (star.get(e)??star.set(e,[]).get(e)).push(i);
    for(const [e,on]of star){
      const S=new Set(on),C=on.slice(0,1);
      while(C.length<6){
        const next=G[C.at(-1)].find(i=>S.has(i)&&!C.includes(i));
        if(next===undefined)throw Error('six-tet edge link not a cycle');
        C.push(next);
      }
      if(possibleAnnularStar(G,C,+process.env.MARKED_SIX_PORT).possible===false)fixedSix.add(e);
    }
  }
  const isShort=e=>edges.get(e)<=5||fixedSix.has(e);
  const L=[...ridges.keys()].map(t=>edgePairs(t.split(',').map(Number))).filter(e=>e.every(x=>!isShort(x)));
  let allowed=L.map(()=>[0,1,2,3,4]); // identity, swaps on the three sides, either 3-cycle
  const missingOrPresent=new Map();
  for(const [e,d]of edges)if(d===3){
    const parts=e.split(',').map(Number),base=[...new Set(facets.filter(t=>parts.every(v=>t.includes(v))).flat())].filter(v=>!parts.includes(v));
    if(base.length===3)missingOrPresent.set(e,ridges.has(key(base)));
  }
  let short = [...ridges.keys()].flatMap(f=>{
    const pairs=edgePairs(f.split(',').map(Number)), tag=pairs.filter(isShort);
    return tag.length===1&&!missingOrPresent.get(tag[0])?[{pairs,tag:tag[0]}]:[];
  });
  function linkBridges(g) {
    // For each old v, candidate moves of v become edges in its primal link.
    const maps=new Map();
    const add=(es,j)=>{
      const vs=[...new Set(es.flatMap(e=>e.split(',')))];
      const moved=j===4?vs:es[j-1].split(',');
      for(const v of moved) {
        if(targetH2Zero && !g.active.has(v))continue;
        const [a,b]=vs.filter(u=>u!==v), e=key([+a,+b]);
        const adj=maps.get(v)??maps.set(v,new Map()).get(v);
        for(const [x,y]of [[a,b],[b,a]])(adj.get(x)??adj.set(x,new Map()).get(x)).set(y,e);
      }
    };
    for(const [i,A] of allowed.entries())for(const j of A)if(j)add(L[i],j);
    for(const {pairs,tag}of short)add(pairs,pairs.indexOf(tag)+1);
    const reject=new Map(), canMove=new Set();
    for(const [v,adj]of maps) {
      const disc=new Map(); let time=0; const bridges=new Set();
      function dfs(x,p) {
        const d=++time; let low=d;disc.set(x,d);
        for(const [y,e]of adj.get(x))if(y!==p) {
          if(disc.has(y))low=Math.min(low,disc.get(y));
          else { const child=dfs(y,x); low=Math.min(low,child); if(child>d)bridges.add(e); }
        }
        return low;
      }
      for(const x of adj.keys())if(!disc.has(x))dfs(x,null);
      if([...adj.values()].reduce((n,a)=>n+a.size,0)>2*bridges.size)canMove.add(v);
      reject.set(v,bridges);
    }
    const rejects = (es,j)=>{
      const vs=[...new Set(es.flatMap(e=>e.split(',')))];
      if(vs.some(v=>!canMove.has(v)))return true;
      return (j===4?vs:es[j-1].split(',')).some(v=>
        reject.get(v)?.has(key(vs.filter(u=>u!==v).map(Number))));
    };
    return {rejects,canMove};
  }
  const faces=[...ridges.keys()].map(f=>{
    const v=f.split(',').map(Number), [a,b]=incident.get(f);
    return {v, a:v.map(x=>4*a+facets[a].indexOf(x)), b:v.map(x=>4*b+facets[b].indexOf(x))};
  });
  const faceId=new Map(faces.map((f,i)=>[key(f.v),i]));
  const idOf=es=>faceId.get(key([...new Set(es.flatMap(e=>e.split(',').map(Number)))]));
  const permutations=(es,m,f)=>{
      if(m===0)return [[0,1,2]];
      if(m===4)return [[1,2,0],[2,0,1]];
      const endpoints=es[m-1].split(',').map(Number), p=[0,1,2];
      const x=f.v.indexOf(endpoints[0]),y=f.v.indexOf(endpoints[1]);
      [p[x],p[y]]=[p[y],p[x]];return [p];
    };
  function forcedCorners() {
    const domains=faces.map(()=>[[0,1,2]]);
    for(const {pairs,tag}of short) {
      const i=idOf(pairs);
      domains[i].push(...permutations(pairs,pairs.indexOf(tag)+1,faces[i]));
    }
    for(const [j,A]of allowed.entries()) {
      const i=idOf(L[j]);domains[i]=A.flatMap(m=>permutations(L[j],m,faces[i]));
    }
    const P=Array.from({length:4*facets.length},(_,i)=>i), size=P.map(()=>1);
    const rep=x=>x===P[x]?x:(P[x]=rep(P[x]));
    function join(a,b) {
      a=rep(a);b=rep(b);if(a===b)return;
      if(size[a]<size[b])[a,b]=[b,a];P[b]=a;size[a]+=size[b];
    }
    for(const [i,f]of faces.entries())for(let j=0;j<3;j++){
      const k=domains[i][0][j];
      if(domains[i].every(p=>p[j]===k))join(f.a[j],f.b[k]);
    }
    const bad=new Map();
    const forbid=(a,b)=>{
      const x=rep(a),y=rep(b);
      if(x===y)throw Error('forced labels violate distinctness despite available identity');
      for(const [u,v]of [[x,y],[y,x]])(bad.get(u)??bad.set(u,new Set()).get(u)).add(v);
    };
    for(let i=0;i<facets.length;i++)for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)forbid(4*i+a,4*i+b);
    for(const f of faces){
      const a=4*Math.floor(f.a[0]/4),b=4*Math.floor(f.b[0]/4);
      const ap=[a,a+1,a+2,a+3].find(x=>!f.a.includes(x));
      const bp=[b,b+1,b+2,b+3].find(x=>!f.b.includes(x));
      for(let j=0;j<4;j++){forbid(ap,b+j);forbid(bp,a+j);}
    }
    const ridgeClasses=faces.map(f=>f.a.map(rep));
    const ridgeBySignature=new Map(), ridgesUsing=new Map();
    for(const [i,roots]of ridgeClasses.entries()){
      const h=key(roots);
      if(ridgeBySignature.has(h))throw Error('forced identification of distinct ridges despite identity');
      ridgeBySignature.set(h,i);
      for(const x of roots)(ridgesUsing.get(x)??ridgesUsing.set(x,[]).get(x)).push(i);
    }
    const rejects=trials=>{
      let blocks=[];
      for(const {f,p}of trials)for(let j=0;j<3;j++){
        const x=rep(f.a[j]),y=rep(f.b[p[j]]);
        if(x===y)continue;
        const chosen=blocks.filter(b=>b.has(x)||b.has(y));
        const merge=new Set([x,y,...chosen.flatMap(b=>[...b])]);
        for(const a of merge)for(const b of merge)if(bad.get(a)?.has(b))return true;
        blocks=blocks.filter(b=>!chosen.includes(b));blocks.push(merge);
      }
      const changed=new Map(), affected=new Set(), signatures=new Set();
      for(const block of blocks){
        const r=Math.min(...block);
        for(const x of block)if(x!==r) {
          changed.set(x,r);
          for(const i of ridgesUsing.get(x)??[])affected.add(i);
        }
      }
      for(const i of affected){
        const h=key(ridgeClasses[i].map(x=>changed.get(x)??x));
        if(signatures.has(h)|| (ridgeBySignature.has(h)&&!affected.has(ridgeBySignature.get(h))))return true;
        signatures.add(h);
      }
      return false;
    };
    const local=(es,m)=>{
      const f=faces[idOf(es)];
      return permutations(es,m,f).every(p=>rejects([{f,p}]));
    };
    const tagPair=(a,b)=>rejects([a,b].map(({pairs,tag})=>{
      const f=faces[idOf(pairs)];
      return {f,p:permutations(pairs,pairs.indexOf(tag)+1,f)[0]};
    }));
    return {local,tagPair};
  }
  function evenCutPruner() {
    if(!targetH2Zero)return ()=>false;
    // With oriented source and target, the odd comparison faces form a dual cut.
    const possiblyOdd=new Set(short.map(s=>idOf(s.pairs)));
    for(const [j,A]of allowed.entries())if(A.some(m=>m>=1&&m<=3))possiblyOdd.add(idOf(L[j]));
    const P=facets.map((_,i)=>i);
    const root=x=>P[x]===x?x:(P[x]=root(P[x]));
    for(const [i,f]of faces.entries())if(!possiblyOdd.has(i))
      P[root(Math.floor(f.a[0]/4))]=root(Math.floor(f.b[0]/4));
    return es=>{
      const f=faces[idOf(es)];
      return root(Math.floor(f.a[0]/4))===root(Math.floor(f.b[0]/4));
    };
  }
  const edgeFace=new Map();
  if(targetH2Zero&&process.env.MARKED_FOUR_ANCHOR)for(const [i,f]of faces.entries())
    for(const e of edgePairs(f.v))(edgeFace.get(e)??edgeFace.set(e,[]).get(e)).push(i);
  function anchorPruner(g) {
    if(!edgeFace.size)return ()=>false;
    const domains=new Map();
    for(const {pairs,tag}of short){
      const i=idOf(pairs);domains.set(i,[[0,1,2],...permutations(pairs,pairs.indexOf(tag)+1,faces[i])]);
    }
    for(const [i,A]of allowed.entries()){
      const n=idOf(L[i]);domains.set(n,A.flatMap(m=>permutations(L[i],m,faces[n])));
    }
    const cache=new Map();
    const word=e=>{
      if(cache.has(e))return cache.get(e);
      const [u,v]=e.split(',').map(Number), incidence=new Map();
      for(const i of edgeFace.get(e)){
        const f=faces[i],a=Math.floor(f.a[0]/4),b=Math.floor(f.b[0]/4);
        for(const t of [a,b])(incidence.get(t)??incidence.set(t,[]).get(t)).push(i);
      }
      const q=[],start=incidence.keys().next().value;
      let t=start,prev=-1,cnt=0;
      do{
        const i=incidence.get(t).find(i=>i!==prev), f=faces[i];
        const a=Math.floor(f.a[0]/4),b=Math.floor(f.b[0]/4), forward=(t===a);
        const E=[f.v.indexOf(u),f.v.indexOf(v)];
        const hit=p=>E.some(x=>!E.includes(p[x]));
        const P=domains.get(i)??[[0,1,2]], event=P.some(hit);
        if(event)cnt++;
        q.push({i,E,forward,event,hit,P});prev=i;t=forward?b:a;
      }while(t!==start);
      if(cnt!==4)throw Error('inconsistent four-event schedule');
      cache.set(e,q);return q;
    };
    function possible(e,i0,P0){
      for(let x=0;x<2;x++){
        let A=[x];
        for(const {i,E,forward,event,hit,P}of word(e)){
          const J=i===i0?P0:P, B=new Set();
          for(const a of A)for(const p of J)if(hit(p)===event){
            const b=E.indexOf(forward?p[E[a]]:p.indexOf(E[a]));
            if(b>=0)B.add(b);
          }
          A=[...B];if(!A.length)break;
        }
        if(A.includes(x))return true;
      }
      return false;
    }
    return (es,m)=>{
      const i=idOf(es),P=permutations(es,m,faces[i]);
      return es.some((e,j)=>m!==j+1&&(g.taint.get(e)??0)===4&&!possible(e,i,P));
    };
  }
  function curvaturePruner(){
    const E=new Set(),tagUses=new Map(),even=[],activeRidges=new Map();
    const add=(es,j)=>{
      activeRidges.set(idOf(es),es);
      for(const e of es)E.add(e);
      if(j===4)even.push(es[0]);
      else {const e=es[j-1];tagUses.set(e,(tagUses.get(e)??0)+1);}
    };
    for(const {pairs,tag}of short)add(pairs,pairs.indexOf(tag)+1);
    for(const [i,A]of allowed.entries())for(const m of A)if(m)add(L[i],m);
    const deg=new Map(),udeg=new Map(),P=new Map(),S=new Map();
    function root(M,x){if(!M.has(x))return x;const y=root(M,M.get(x));M.set(x,y);return y;}
    function union(M,a,b){a=root(M,a);b=root(M,b);if(a===b)return false;M.set(a,b);return true;}
    for(const e of E){
      const [a,b]=e.split(',');
      for(const v of [a,b])deg.set(v,(deg.get(v)??0)+1);
      union(P,a,b);
    }
    const withCycle=new Set(),evencount=new Map();
    for(const [e,k]of tagUses)if(k>=2){
      const [a,b]=e.split(',');
      for(const v of [a,b])udeg.set(v,(udeg.get(v)??0)+1);
      if(!union(S,a,b))withCycle.add(root(P,a));
    }
    for(const e of even){
      const x=root(P,e.split(',')[0]);evencount.set(x,(evencount.get(x)??0)+1);
    }
    const groups=new Map(),rankTooLow=new Set();
    const minRank=targetH2Zero?7:6;
    for(const [i,es]of activeRidges){
      const x=root(P,es[0].split(',')[0]);
      (groups.get(x)??groups.set(x,new Set()).get(x)).add(i);
    }
    for(const [x,F]of groups){
      // In a closed homology-zero source, the two-cycle rank of this
      // candidate ridge component is the dual cut-space rank on its support.
      const Q=facets.map((_,i)=>i);
      const r=a=>Q[a]===a?a:(Q[a]=r(Q[a]));
      let components=Q.length;
      for(const [i,f]of faces.entries())if(!F.has(i)){
        const a=r(Math.floor(f.a[0]/4)),b=r(Math.floor(f.b[0]/4));
        if(a!==b){Q[a]=b;components--;}
      }
      if(components-1<minRank)rankTooLow.add(x);
    }
    return es=>es.some(e=>e.split(',').some(v=>
      (deg.get(v)??0)+(udeg.get(v)??0)<6||rankTooLow.has(root(P,v))||
      (!withCycle.has(root(P,v))&&(evencount.get(root(P,v))??0)<4)));
  }
  const rounds=[];
  function graph(){
    const owners=new Map();
    for(const [i,es]of L.entries())for(const [j,e]of es.entries())if(allowed[i].includes(j+1)||allowed[i].includes(4))
      (owners.get(e)??owners.set(e,[]).get(e)).push(i);
    const taint=new Map();
    for(const {pairs,tag}of short)for(const e of pairs)
      if(e!==tag)taint.set(e,(taint.get(e)??0)+1);
    for(const [i,es]of L.entries())for(const [j,e]of es.entries())
      if(allowed[i].some(m=>m!==0&&m!==j+1))taint.set(e,(taint.get(e)??0)+1);
    const dirty=[...owners.keys()].filter(e=>(taint.get(e)??0)>=4);
    const adj=new Map();
    for(const e of dirty){const [u,v]=e.split(',').map(Number);for(const [a,b]of [[u,v],[v,u]])(adj.get(a)??adj.set(a,[]).get(a)).push(b);}
    const parent=new Map(),dep=new Map(),tree=new Set();
    for(const s of adj.keys())if(!dep.has(s)){
      dep.set(s,0);const todo=[s];
      for(const v of todo)for(const u of adj.get(v))if(!dep.has(u)){dep.set(u,dep.get(v)+1);parent.set(u,v);todo.push(u);tree.add(key([u,v]));}
    }
    const sig=new Map([...owners.keys()].map(e=>[e,0n]));
    let n=0;
    for(const e of dirty)if(!tree.has(e)){
      const m=1n<<BigInt(n++);sig.set(e,m);
      let [u,v]=e.split(',').map(Number);
      while(u!==v){
        if(dep.get(u)<dep.get(v))[u,v]=[v,u];
        const p=parent.get(u),h=key([p,u]);sig.set(h,sig.get(h)|m);u=p;
      }
    }
    return {owners,sig,rank:n,dirty:dirty.length,taint,active:new Set(dirty.flatMap(e=>e.split(',')))};
  }
  for(;;){
    const g=graph();
    const links=linkBridges(g),linkReject=links.rejects,corners=forcedCorners(),noOdd=evenCutPruner(),noAnchor=anchorPruner(g),curvature=curvaturePruner();
    const ring=new Map();
    for(const s of short)if(edges.get(s.tag)===3)
      (ring.get(s.tag)??ring.set(s.tag,[]).get(s.tag)).push(s);
    const fewEvents=(es,m)=>es.some((e,j)=>m!==j+1&&(g.taint.get(e)??0)<4);
    const impossible=new Set();
    for(const group of ring.values()){
      const possible=new Set();
      for(const [i,a]of group.entries())for(const b of group.slice(i+1))if(!corners.tagPair(a,b)){
        possible.add(a);possible.add(b);
      }
      for(const a of group)if(!possible.has(a))impossible.add(a);
    }
    const nextShort=short.filter(s=>!impossible.has(s)).filter(({pairs,tag})=>
      !(targetH2Zero && pairs.some(e=>e.split(',').some(v=>!g.active.has(v))))
      && !curvature(pairs) && !fewEvents(pairs,pairs.indexOf(tag)+1) && !noAnchor(pairs,pairs.indexOf(tag)+1) && !noOdd(pairs) && !linkReject(pairs,pairs.indexOf(tag)+1) && !corners.local(pairs,pairs.indexOf(tag)+1));
    let gone=short.length-nextShort.length;
    const next=allowed.map((A,i)=>A.filter(m=>{
      if(m===0)return true;
      const ids=L[i].flatMap((e,j)=>g.owners.get(e)?.length===1?[j]:[]);
      const code=j=>m===4?1+j:m===j+1?4:0;
      let reject=targetH2Zero&&L[i].some(e=>e.split(',').some(v=>!g.active.has(v)));
      for(const a of ids){
        if(code(a)!==0&&g.sig.get(L[i][a])===0n)reject=true;
        for(const b of ids)if(a<b&&code(a)!==code(b)&&g.sig.get(L[i][a])===g.sig.get(L[i][b]))reject=true;
      }
      if(curvature(L[i])||fewEvents(L[i],m)||noAnchor(L[i],m)||(m<=3&&noOdd(L[i]))||linkReject(L[i],m)||corners.local(L[i],m))reject=true;
      if(reject)++gone;
      return !reject;
    }));
    rounds.push({edges:g.owners.size,dirty:g.dirty,rank:g.rank,removed:gone});
    if(!gone)return {allLong:L.length,rounds,fixedSix:fixedSix.size,provesUniqueIfH2Zero:g.rank===0,targetH2ZeroAssumed:targetH2Zero,
      oddRidges:[...short.map(s=>key(faces[idOf(s.pairs)].v)),...L.flatMap((es,i)=>
        allowed[i].some(m=>m>=1&&m<=3)?[key(faces[idOf(es)].v)]:[])],
      fixedVertices:[...new Set(facets.flat())].filter(v=>!links.canMove.has(String(v))),
      shortTags:short.map(({pairs,tag})=>({ridge:faces[idOf(pairs)].v,tag}))};
    allowed=next;short=nextShort;
  }
};
if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
const [source,option]=process.argv.slice(2);
if(!source)throw Error('Usage: node verify-dirty-cycle-modes.mjs facets.dat');
const T=fs.readFileSync(source,'utf8').split('\n').filter(x=>/^\s*\d+\s+\d+\s+\d+\s+\d+\s*$/.test(x)).map(x=>x.trim().split(/\s+/).map(Number));
if(!T.length||new Set(T.map(t=>t.slice().sort((a,b)=>a-b).join(','))).size!==T.length)throw Error('invalid facet list');
if(option!==undefined&&option!=='--target-h2-zero')throw Error('Unknown option');
const { shortTags, oddRidges, ...result }=check(T,option!==undefined);
console.log(JSON.stringify({facets:T.length,...result}));
if(!result.provesUniqueIfH2Zero)process.exitCode=2;
}
