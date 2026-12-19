import assert from 'node:assert/strict';

const combinations=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>combinations(a.slice(i+1),n-1).map(t=>[x,...t]));
const ascending=a=>a.slice().sort((a,b)=>a-b);
const key=a=>ascending(a).join(',');
const permutations=a=>a.length?a.flatMap((x,i)=>permutations(a.filter((_,j)=>i!==j)).map(t=>[x,...t])):[[]];
const S3=permutations([0,1,2]);
const highest=x=>x.toString(2).length-1;
const bit=i=>1n<<BigInt(i);
const numeric=(a,b)=>a<b?-1:a>b?1:0;
function reducedBasis(cols){
  const M=new Map();
  for(let x of cols)while(x){
    const m=highest(x);
    if(!M.has(m)){M.set(m,x);break;}
    x^=M.get(m);
  }
  for(const [i,x]of [...M].sort(([a],[b])=>a-b))for(const [j,y]of M)
    if(j>i&&y&bit(i))M.set(j,y^x);
  return [...M.values()].sort(numeric);
}
function remap(x,array){
  let y=0n;
  for(let j=0;j<array.length;j++)if(x&bit(j))y^=array[j];
  return y;
}
function canonical({ports,es,faces,cover,W}){
  let best=null;
  function visit(i,ren,P){
    if(i<3){
      const fresh=ports[i].filter(v=>!ren.has(v));
      for(const order of permutations(fresh)){
        const N=new Map(ren);
        for(const v of order)N.set(v,N.size);
        visit(i+1,N,P.concat([ascending(ports[i].map(v=>N.get(v)))]));
      }
      return;
    }
    const fix=t=>ascending(t.map(v=>ren.get(v)));
    const edges=es.map(fix).sort((p,q)=>key(p).localeCompare(key(q)));
    const index=new Map(edges.map((e,i)=>[key(e),i]));
    const M=es.map(e=>bit(index.get(key(fix(e)))));
    const triples=faces.map(fix).sort((p,q)=>key(p).localeCompare(key(q)));
    const sets=[...new Map(cover.map(t=>fix(t)).map(t=>[key(t),t])).values()];
    const minimal=sets.filter(t=>!sets.some(s=>s.length<t.length&&s.every(x=>t.includes(x))))
      .sort((p,q)=>key(p).localeCompare(key(q)));
    const W2=reducedBasis(W.map(x=>remap(x,M)));
    const code=JSON.stringify([P,edges,triples,minimal,W2.map(x=>x.toString(16))]);
    if(best===null||code<best.code)best={code,ports:P,es:edges,faces:triples,cover:minimal,W:W2,n:ren.size};
  }
  visit(0,new Map(),[]);
  return best;
}
const base=canonical({ports:[[0,1,2],[0,1,3],[0,2,3]],es:combinations([0,1,2,3],2),
  faces:combinations([0,1,2,3],3),cover:[[0,1,2,3]],W:[]});
const timing={degenerate:0,facial:0,cycle:0,portCycle:0,valid:0,zeroFromNonzero:0,rootCommon:0};
function compose(children,glues,parentPorts,{root=false}={}){
  const offsets=children.map((_,i)=>children.slice(0,i).reduce((s,p)=>s+p.n,0));
  const P=Array.from({length:children.reduce((s,p)=>s+p.n,0)},(_,i)=>i);
  const rep=i=>P[i]===i?i:P[i]=rep(P[i]), orig=(i,t)=>t.map(v=>offsets[i]+v);
  const faceId=(i,t)=>i+':'+key(t);
  const allowed=new Set();
  for(const [i,a,j,b,perm]of glues){
    const t=children[i].ports[a],z=children[j].ports[b];
    const X=orig(i,t),Y=orig(j,z);
    for(let h=0;h<3;h++)P[rep(X[h])]=rep(Y[perm[h]]);
    allowed.add([faceId(i,t),faceId(j,z)].sort().join('|'));
  }
  const apply=(i,t)=>ascending(orig(i,t).map(rep)), faceMap=new Map(), edgeMap=new Map(),covers=[];
  for(const [i,Q]of children.entries()){
    for(const e of Q.es){
      const a=apply(i,e);
      if(a[0]===a[1]){timing.degenerate++;return null;}
      edgeMap.set(key(a),a);
    }
    for(const f of Q.faces){
      const t=apply(i,f),s=key(t), id=faceId(i,f);
      if(faceMap.has(s)){
        const A=faceMap.get(s);
        if(A.on.length!==1||!allowed.has([A.on[0],id].sort().join('|'))){timing.facial++;return null;}
        A.on.push(id);
      }else faceMap.set(s,{t,on:[id]});
    }
    for(const c of Q.cover)covers.push([...new Set(apply(i,c))]);
  }
  const es=[...edgeMap.values()], E=new Map(es.map((e,i)=>[key(e),i]));
  const toRow=e=>bit(E.get(key(e)));
  const all=[];
  for(const [i,Q]of children.entries()){
    const M=Q.es.map(e=>toRow(apply(i,e)));
    all.push(...Q.W.map(x=>remap(x,M)));
  }
  for(const [i,a]of glues)all.push(combinations(apply(i,children[i].ports[a]),2).reduce((x,e)=>x|toRow(e),0n));
  const ports=parentPorts.map(([i,a])=>apply(i,children[i].ports[a]));
  const visible=new Set(ports.flat());
  const publicEdges=es.filter(e=>e.every(v=>visible.has(v)));
  const active=publicEdges.reduce((x,e)=>x|toRow(e),0n);
  const privateBasis=new Map(),relative=[];
  for(let x of all){
    let y=x&~active;
    while(y){
      const m=highest(y);
      if(!privateBasis.has(m)){privateBasis.set(m,x);break;}
      x^=privateBasis.get(m);y=x&~active;
    }
    if(!y)relative.push(x);
  }
  const W=reducedBasis(relative);
  if(W.length<relative.length){timing.cycle++;return null;}
  if(!root&&process.env.STACK_FRONTIER_PORT_TEST){
    const cols=W.concat(ports.map(f=>combinations(f,2).reduce((x,e)=>x|toRow(e),0n)));
    if(reducedBasis(cols).length<cols.length){timing.portCycle++;return null;}
  }
  timing.valid++;
  if(root){
    const common=covers[0].filter(v=>covers.every(q=>q.includes(v)));
    if(common.length)timing.rootCommon++;
    return {common};
  }
  const project=new Map(publicEdges.map((e,i)=>[key(e),i]));
  const map=es.map(e=>project.has(key(e))?bit(project.get(key(e))):0n);
  return canonical({ports,es:publicEdges,faces:[...faceMap.values()].map(a=>a.t)
    .filter(t=>t.every(v=>visible.has(v))),
    cover:covers.map(t=>t.filter(v=>visible.has(v))),W:W.map(x=>remap(x,map))});
}
function grow(children){
  const out=new Map();
  for(const a of S3)for(const b of S3)for(const c of S3){
    const state=compose(children,[[0,1,1,0,a],[0,2,2,0,b],[1,2,2,1,c]],[[0,0],[1,1],[2,2]]);
    if(state){
      if(state.W.length===0&&children.some(Q=>Q.W.length))timing.zeroFromNonzero++;
      out.set(state.code,state);
    }
  }
  return out;
}
assert.equal(base.n,4);
const first=grow([base,base,base]);
console.log({oneLevel:first.size,timing:{...timing},
  shapes:[...first.values()].map(x=>[x.n,x.W.length,x.cover.length])});

const budget=+(process.env.STACK_FRONTIER_BUDGET??3);
const layer=[new Map([[base.code,base]]),first],known=new Map([...layer[0],...layer[1]]);
for(let m=2;m<=budget;m++){
  const here=new Map();
  for(let a=0;a<m;a++)for(let b=0;b<m-a;b++){
    const c=m-1-a-b;
    for(const A of layer[a].values())for(const B of layer[b].values())for(const C of layer[c].values()){
      for(const [code,Q]of grow([A,B,C]))if(!known.has(code))here.set(code,Q);
    }
  }
  layer.push(here);for(const [w,Q]of here)known.set(w,Q);
  console.log({m,newStates:here.size,total:known.size,timing:{...timing}});
}

function rootCounts(children){
  const port=(i,j)=>j<i?j:j-1;
  const edges=combinations([0,1,2,3],2).map(([i,j])=>[i,port(i,j),j,port(j,i)]);
  const offsets=children.map((_,i)=>children.slice(0,i).reduce((s,p)=>s+p.n,0));
  const orig=(i,t)=>t.map(v=>v+offsets[i]);
  const allowed=new Set(edges.map(([i,a,j,b])=>[i+':'+key(children[i].ports[a]),j+':'+key(children[j].ports[b])].join('|')));
  const cornerEdges=children.flatMap((Q,i)=>Q.es.map(e=>orig(i,e)));
  const allFaces=children.flatMap((Q,i)=>Q.faces.map(f=>[orig(i,f),i+':'+key(f)]));
  let nodes=0,valid=0,nonCommon=0;
  function visit(j,P,glues){
    nodes++;
    if(j===edges.length){
      const state=compose(children,glues,[],{root:true});
      if(state){valid++;if(!state.common.length)nonCommon++;}
      return;
    }
    const [i,a,h,b]=edges[j],A=orig(i,children[i].ports[a]),B=orig(h,children[h].ports[b]);
    for(const perm of S3){
      const N=P.slice(),q=v=>N[v]===v?v:N[v]=q(N[v]);
      for(let k=0;k<3;k++)N[q(A[k])]=q(B[perm[k]]);
      if(cornerEdges.some(([u,v])=>q(u)===q(v)))continue;
      const faces=new Map();
      let bad=false;
      for(const [f,id]of allFaces){
        const k=key(f.map(q)),a=faces.get(k);
        if(a===undefined)faces.set(k,id);
        else if(a===null||!allowed.has(a+'|'+id)){bad=true;break;}
        else faces.set(k,null);
      }
      if(!bad)visit(j+1,N,glues.concat([[i,a,h,b,perm]]));
    }
  }
  visit(0,Array.from({length:children.reduce((s,p)=>s+p.n,0)},(_,i)=>i),[]);
  return {nodes,valid,nonCommon};
}
if(process.env.STACK_FRONTIER_ROOT!==undefined){
  const bound=+process.env.STACK_FRONTIER_ROOT;
  assert(bound<=budget);
  for(let m=0;m<=bound;m++){
    let nodes=0,valid=0,nonCommon=0,cases=0;
    for(let a=0;a<=m;a++)for(let b=a;b<=m-a;b++)for(let c=b;c<=m-a-b;c++){
      const d=m-a-b-c;if(d<c)continue;
      for(const A of layer[a].values())for(const B of layer[b].values())
        for(const C of layer[c].values())for(const D of layer[d].values()){
          const r=rootCounts([A,B,C,D]);cases++;nodes+=r.nodes;valid+=r.valid;nonCommon+=r.nonCommon;
        }
    }
    console.log({rootBudget:m,cases,nodes,valid,nonCommon});
  }
}
if(process.env.STACK_FRONTIER_SUMMARY){
  const stats={}, meta=new Set();
  for(const X of known.values()){
    const G=Array.from({length:X.n},()=>[]);
    for(const [i,j]of X.es){G[i].push(j);G[j].push(i);}
    let c=0;const seen=new Set();
    for(let i=0;i<X.n;i++)if(!seen.has(i)){
      c++;const q=[i];seen.add(i);
      for(const j of q)for(const k of G[j])if(!seen.has(k)){seen.add(k);q.push(k);}
    }
    const b1=X.es.length-X.n+c;
    const common=X.cover[0].filter(v=>X.cover.every(a=>a.includes(v)));
    const tag=[X.n,X.es.length,X.W.length,b1-3-X.W.length,common.length].join(':');
    stats[tag]=(stats[tag]??0)+1;
    meta.add(JSON.stringify([X.ports,X.es,X.faces,X.cover]));
  }
  console.log({stats,withoutW:meta.size});
}

function leafColorable(A,Q,perms){
  // In each one-level state the frontier graph is complete.
  // Thus no two of its distinct vertices may be identified.
  const q=Array(Q.n).fill(-1);
  for(const [i,p]of perms.entries())for(let j=0;j<3;j++){
    const v=Q.ports[i][p[j]], w=A.ports[i][j];
    if(q[v]!==-1&&q[v]!==w)return false;
    q[v]=w;
  }
  return Q.es.every(([x,y])=>q[x]!==q[y]);
}
if(process.env.STACK_FRONTIER_LEAF_ROOT){
  for(const [m,L]of layer.entries())if(m>0){
    let legal=0,bad=0;
    for(const Q of L.values())if(Q.W.length===0)for(const A of first.values())for(const a of S3)for(const b of S3)for(const c of S3){
      if(!leafColorable(A,Q,[a,b,c]))continue;
      const r=compose([A,Q],[[0,0,1,0,a],[0,1,1,1,b],[0,2,1,2,c]],[],{root:true});
      if(r){legal++;if(!r.common.length)bad++;}
    }
    console.log({leafRootBudget:m,states:L.size,zeroW:[...L.values()].filter(Q=>!Q.W.length).length,legal,bad});
  }
}
if(process.env.STACK_FRONTIER_PORT_TYPES){
  const types={};let firstDisjoint=null;
  for(const [m,L]of layer.entries())for(const X of L.values()){
    const inter=combinations(X.ports,2).map(([a,b])=>a.filter(v=>b.includes(v)).length).sort();
    const tag=inter.join(':');types[tag]=(types[tag]??0)+1;
    if(!firstDisjoint&&inter[0]===0&&inter[1]>0)firstDisjoint={m,code:X.code};
  }
  console.log({types,firstDisjoint});
}
