import fs from 'node:fs';
import assert from 'node:assert/strict';
import {check} from './verify-dirty-cycle-modes.mjs';
import {boundedPortCut} from './port-cut.mjs';

const T0=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const key=a=>[...a].sort((a,b)=>a-b).join(',');
const sets=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),n-1).map(b=>[x,...b]));
const build=T=>{
  const F=new Map(),E=new Map(),V=new Map(),G=T.map(()=>[]), edgeFaces=new Map();
  const append=(M,e,i)=>(M.get(e)??M.set(e,[]).get(e)).push(i);
  for(const [i,t]of T.entries()){
    for(const f of sets(t,3))append(F,key(f),i);
    for(const e of sets(t,2))append(E,key(e),i);
    for(const u of t)append(V,u,i);
  }
  for(const [f,l] of F){
    for(const e of sets(f.split(',').map(Number),2))append(edgeFaces,key(e),f);
    assert.equal(l.length,2);
    const [i,j]=l;G[i].push([j,f]);G[j].push([i,f]);
  }
  return {F,E,V,G,edgeFaces};
};
const replace=(T,drop,add)=>{
  const removed=new Set(drop), U=T.filter((_,i)=>!removed.has(i)).concat(add);
  assert.equal(new Set(U.map(key)).size,U.length);return U;
};
// Rebuild the intended dual graph by vertex replacement, separately from
// the replacement facet lists. Check every port and preserve every outside edge.
function replay(T, old, dropped, newTetrahedra, groups, capEdges=null) {
  const drop=new Set(dropped);
  const carry=Array(T.length).fill(-1), kept=T.length-drop.size;
  let next=0;
  for(let i=0;i<T.length;i++)if(!drop.has(i))carry[i]=next++;
  const expected=new Set();
  for(const [f,on]of old.F) {
    const [a,b]=on, A=carry[a],B=carry[b];
    if(A>=0&&B>=0)expected.add(key([A,B]));
    if((A>=0)!==(B>=0)){
      const g=groups.findIndex(S=>S.has(f));
      assert(g>=0,'external port is missing in expected grouping');
      expected.add(key([Math.max(A,B),kept+g]));
    }
  }
  if(capEdges)for(const [a,b]of capEdges)expected.add(key([kept+a,kept+b]));
  else if(groups.length===2)expected.add(key([kept,kept+1]));
  else if(groups.length===3)for(const [a,b]of [[0,1],[0,2],[1,2]])expected.add(key([kept+a,kept+b]));
  else if(groups.length===4)for(const [a,b]of [[0,1],[0,2],[1,3],[2,3]])expected.add(key([kept+a,kept+b]));
  const U=replace(T,dropped,newTetrahedra);
  assert.deepEqual(new Set([...build(U).F.values()].map(key)),expected);
  return U;
}
function smallMembrane(old,base,u,v){
  if(process.env.MARKED_GRAPH_MEMBRANE){
    const r=x=>sets(base,2).map(f=>key([...f,x]));
    const U=r(u),V=r(v);
    const insideIndices=sets(base,2).map(e=>old.F.get(key([...e,u])).find(i=>old.F.get(key([...e,v])).includes(i)));
    assert(insideIndices.every(x=>x!==undefined));
    const O=new Set(insideIndices),w=f=>old.F.get(f).find(i=>!O.has(i));
    const cut=boundedPortCut(old.G,insideIndices,V.map(w),U.map(w),process.env.MARKED_FIVE_MEMBRANE?8:6);
    if(!cut)return 0;
    assert(U.every(f=>cut.includes(f))&&V.every(f=>!cut.includes(f)));
    return cut.length-3;
  }
  const boundary=sets(base,2).map(key), forbidden=new Set([u,v].flatMap(x=>sets(base,2).map(e=>key([...e,x]))));
  for(const x of base)forbidden.add(key([u,v,x]));
  // The 3-face cone test is linear in the degree of the smallest boundary edge.
  const [a,b,c]=base;
  const census=old.edgeFaces.get(key([a,b]));
  for(const f of census){
    const w=f.split(',').map(Number).find(x=>x!==a&&x!==b);
    if(w!==u&&w!==v&&w!==c&&old.F.has(key([w,a,c]))&&old.F.has(key([w,b,c])))return 3;
  }
  if(!process.env.MARKED_FIVE_MEMBRANE)return 0;
  const around=new Map();
  const rows=e=>around.get(e)??around.set(e,(old.edgeFaces.get(e)??[]).filter(f=>!forbidden.has(f))).get(e);
  const visit=(odd,chosen)=>{
    if(!odd.size)return chosen.size;
    if(odd.size>3*(5-chosen.size)||chosen.size===5)return 0;
    const e=[...odd].reduce((a,b)=>rows(a).length<=rows(b).length?a:b);
    for(const f of rows(e))if(!chosen.has(f)){
      const B=new Set(odd);
      for(const h of sets(f.split(',').map(Number),2).map(key))if(!B.delete(h))B.add(h);
      const n=visit(B,new Set([...chosen,f]));if(n)return n;
    }
    return 0;
  };
  return visit(new Set(boundary),new Set());
}
function splitFour(T,old){
  const known=new Set(T.map(key)),seen=new Set();
  for(const h of old.F.keys()){
    const tri=h.split(',').map(Number);
    for(const v of old.V.keys())if(!tri.includes(v)){
      const f=key([...tri,v]);
      if(seen.has(f))continue;seen.add(f);
      if(known.has(f))continue;
      const cap=f.split(',').map(Number),cut=new Set(sets(cap,3).map(key));
      if(![...cut].every(g=>old.F.has(g)))continue;
      const q=[0],at=new Set(q);
      for(const a of q)for(const [b,g]of old.G[a])if(!cut.has(g)&&!at.has(b)){q.push(b);at.add(b);}
      assert(at.size>0&&at.size<T.length);
      assert([...cut].every(g=>old.F.get(g).filter(i=>at.has(i)).length===1));
      const parts=[T.filter((_,i)=>at.has(i)).concat([cap]),T.filter((_,i)=>!at.has(i)).concat([cap])];
      assert(parts.every(U=>U.length>=5&&U.length<T.length));
      for(const U of parts)build(U);
      return {cap,parts};
    }
  }
  return null;
}
function stackedFill(boundary){
  let F=boundary;
  const fill=[];
  while(F.length>4){
    const verts=[...new Set(F.flat())];
    const v=verts.find(x=>F.filter(f=>f.includes(x)).length===3);
    if(v===undefined)return null;
    const star=F.filter(f=>f.includes(v));
    const base=[...new Set(star.flat())].filter(x=>x!==v);
    if(base.length!==3||F.some(f=>key(f)===key(base)))return null;
    fill.push([v,...base]);F=F.filter(f=>!f.includes(v)).concat([base]);
  }
  fill.push([...new Set(F.flat())]);
  return fill;
}
function repairStackedFill(fill,boundary,exists,edgeExists){
  const ports=new Set(boundary.map(key));
  const tris=[...new Map(fill.flatMap(t=>sets(t,3)).map(f=>[key(f),f])).values()];
  let T=fill;
  for(const f of tris)if(!ports.has(key(f))&&exists(key(f))){
    const old=T.filter(t=>f.every(v=>t.includes(v)));
    assert.equal(old.length,2);
    const uv=old.map(t=>t.find(v=>!f.includes(v)));
    assert(!edgeExists(key(uv))&&!T.some(t=>uv.every(v=>t.includes(v))));
    T=T.filter(t=>!old.includes(t)).concat(sets(f,2).map(e=>[...uv,...e]));
  }
  return T;
}
function splitRigid(T,old,primeTwoSided=false,smallSix=false){
  const fixed=new Set();
  for(const f of old.F.keys())
    if(sets(f.split(',').map(Number),2).filter(e=>old.E.get(key(e)).length<=5).length>=2)fixed.add(f);
  const seen=new Set(),apex=1+Math.max(...T.flat()),maxCut=+process.env.MARKED_RIGID_CUT_LIMIT||(primeTwoSided?8:6);
  for(let i=0;i<T.length;i++)if(!seen.has(i)){
    const q=[i],part=new Set(q);seen.add(i);
    for(const a of q)for(const [b,f]of old.G[a])
      if(fixed.has(f)&&!part.has(b)){q.push(b);part.add(b);seen.add(b);}
    if(Math.min(q.length,T.length-q.length)<=(smallSix?3:6))continue;
    let cut=new Set(),repaired=null;let fullyFixed=true;
    for(const a of q)for(const [b,f]of old.G[a]){
      if(!part.has(b))cut.add(f);else if(!fixed.has(f))fullyFixed=false;
    }
    if(!fullyFixed)continue;
    if(primeTwoSided&&cut.size===10&&maxCut<10){
      // A 3-port tetrahedron can cross the cut without changing any of
      // the existing transports. If it enters the rigid side, the three
      // marked faces fix all four of its labels.
      const ports=new Map();
      for(const f of cut)for(const i of old.F.get(f))ports.set(i,(ports.get(i)??0)+1);
      const move=[...ports].find(([i,k])=>k===3&&Math.min(part.size+(part.has(i)?-1:1),
        T.length-part.size+(part.has(i)?1:-1))>8);
      if(move){
        const i=move[0];repaired={facet:T[i],direction:part.has(i)?'remove':'absorb'};
        if(!part.delete(i)){part.add(i);q.push(i);}else q.splice(q.indexOf(i),1);
        cut=new Set();
        for(const a of q)for(const [b,f]of old.G[a])if(!part.has(b))cut.add(f);
        assert.equal(cut.size,8);
      }
    }
    if(cut.size<6||cut.size>maxCut||Math.min(q.length,T.length-q.length)<=(smallSix?3:cut.size))continue;
    const boundary=[...cut].map(f=>f.split(',').map(Number)), counts=new Map();
    const verts=new Set(boundary.flat());
    for(const f of boundary)for(const e of sets(f,2)){
      const k=key(e);counts.set(k,(counts.get(k)??0)+1);
    }
    if(verts.size-counts.size+boundary.length!==2||[...counts.values()].some(n=>n!==2))continue;
    function connected(rows){
      if(!rows.size)return false;
      const q=[rows.keys().next().value],S=new Set(q);
      for(const a of q)for(const b of rows.get(a))if(!S.has(b)){q.push(b);S.add(b);}
      return S.size===rows.size;
    }
    const skeleton=new Map(),links=new Map();
    const put=(M,a,b)=>(M.get(a)??M.set(a,new Set()).get(a)).add(b);
    for(const [e]of counts){
      const [a,b]=e.split(',').map(Number);
      put(skeleton,a,b);put(skeleton,b,a);
    }
    if(!connected(skeleton))continue;
    for(const f of boundary)for(const a of f){
      const [b,c]=f.filter(x=>x!==a),M=links.get(a)??links.set(a,new Map()).get(a);
      put(M,b,c);put(M,c,b);
    }
    if([...links.values()].some(M=>[...M.values()].some(a=>a.size!==2)||!connected(M)))continue;
    // All labels of a boundary vertex follow through its fixed star in the ball side.
    if([...verts].some(v=>{
      const star=q.filter(i=>T[i].includes(v)), good=new Set(star), M=new Map(star.map(i=>[i,new Set()]));
      for(const i of star)for(const [j,f]of old.G[i])if(good.has(j)&&f.split(',').map(Number).includes(v))put(M,i,j);
      return !connected(M);
    }))continue;
    if(cut.size!==6&&!(cut.size===8&&primeTwoSided)){
      // For a larger sphere certify distinct boundary labels via forced
      // inequivalence in a tetrahedron, or via two different tets/ridges
      // that would become the same cell if those labels merged.
      const distinct=new Set();
      for(const i of q)for(const e of sets(T[i],2))distinct.add(key(e));
      for(const i of q)for(const [j,f]of old.G[i])if(i<j&&part.has(j)){
        const S=new Set(f.split(',').map(Number));
        distinct.add(key([T[i].find(v=>!S.has(v)),T[j].find(v=>!S.has(v))]));
      }
      for(const [i,f]of boundary.entries())for(const g of boundary.slice(i+1)){
        const u=f.filter(x=>!g.includes(x)),v=g.filter(x=>!f.includes(x));
        if(u.length===1&&v.length===1)distinct.add(key([u[0],v[0]]));
      }
      if(!sets([...verts],2).every(e=>distinct.has(key(e))))continue;
    }
    const remaining=new Map();
    for(let a=0;a<T.length;a++)if(!part.has(a))
      remaining.set(a,new Set(old.G[a].filter(([b])=>!part.has(b)).map(([b])=>b)));
    if(!connected(remaining))continue;
    const caps=[boundary.map(f=>[...f,apex]),boundary.map(f=>[...f,apex])];
    if(smallSix){
      const stacked=stackedFill(boundary);
      for(const side of [true,false]){
        const s=Number(!side), inside=on=>on?.some(i=>part.has(i)===side);
        if(stacked){
          caps[s]=repairStackedFill(stacked,boundary,f=>inside(old.F.get(f)),
            e=>inside(old.E.get(e)));
        }else if(cut.size===8){
          for(const uv of sets([...verts],2))if(!counts.has(key(uv))){
            const equator=[...verts].filter(w=>!uv.includes(w));
            const good=sets(equator,2).some(d=>!counts.has(key(d))&&
              equator.filter(w=>!d.includes(w)).every(w=>inside(old.F.get(key([...d,w])))));
            if(!good)continue;
            assert(!inside(old.E.get(key(uv))));
            caps[s]=sets(equator,2).filter(e=>counts.has(key(e))).map(e=>[...uv,...e]);
            break;
          }
        }
      }
    }
    if(caps[0].length>=T.length-part.size||caps[1].length>=part.size)continue;
    const parts=[T.filter((_,i)=>part.has(i)).concat(caps[0]),T.filter((_,i)=>!part.has(i)).concat(caps[1])];
    for(const t of parts)build(t);
    return {cut:[...cut],parts,repaired};
  }
  return null;
}
function reduceRecognizedStacked(T,old){
  // Coarse frontier certificate in verify-stacked-frontier-coarse.mjs (m<=8).
  for(const [center,on]of old.V)if(on.length>=10&&on.length<=20&&on.length%2===0){
    const boundary=on.map(i=>T[i].filter(v=>v!==center));
    const fill=stackedFill(boundary);
    if(!fill)continue;
    const side=new Set(on),present=a=>a?.some(i=>!side.has(i));
    const caps=repairStackedFill(fill,boundary,f=>present(old.F.get(f)),e=>present(old.E.get(e)));
    assert(caps.length<on.length);
    const ports=new Set(boundary.map(key)),groups=caps.map(t=>new Set(sets(t,3).map(key).filter(f=>ports.has(f))));
    const capEdges=sets(caps.map((_,i)=>i),2).filter(([i,j])=>caps[i].filter(v=>caps[j].includes(v)).length===3);
    return {T:replay(T,old,on,caps,groups,capEdges),center,caps:caps.length,star:on.length};
  }
  return null;
}
function reduceOctPair(T,old){
  const oct=new Map();
  for(const [v,on]of old.V)if(on.length===8){
    const label=[...new Set(on.flatMap(i=>T[i]))].filter(w=>w!==v);
    if(label.length===6&&label.every(w=>old.E.get(key([v,w])).length===4))oct.set(v,on);
  }
  for(const [s,A]of oct)for(const t of new Set(A.flatMap(i=>T[i])))if(s<t&&oct.has(t)){
    const B=oct.get(t), on=[...new Set([...A,...B])], inside=new Set(on);
    assert.equal(on.length,12);
    const boundary=[...old.F].filter(([,ids])=>ids.filter(i=>inside.has(i)).length===1).map(([f])=>f);
    if(!boundary.length)continue; // closed C4*C3; peeling handles it
    assert.equal(boundary.length,8);
    const apex=1+Math.max(...T.flat()), cap=boundary.map(f=>[...f.split(',').map(Number),apex]);
    const groups=boundary.map(f=>new Set([f])), capEdges=sets(cap.map((_,i)=>i),2)
      .filter(([a,b])=>cap[a].filter(v=>cap[b].includes(v)).length===3);
    return {T:replay(T,old,on,cap,groups,capEdges),edge:[s,t]};
  }
  return null;
}
function reduceStackedSix(T,old){
  for(const [center,on]of old.V)if(on.length===8){
    let boundary=on.map(i=>T[i].filter(v=>v!==center));
    const labels=[...new Set(boundary.flat())], side=new Set(on);
    if(!labels.every(v=>old.E.get(key([v,center])).length<=5))continue;
    let fill=stackedFill(boundary), absorbed=null;
    if(!fill){
      // An octahedron exterior tetrahedron with two ports adds
      // the opposite diagonal of their quadrilateral. The new
      // eight-face boundary is stacked.
      const outside=new Map();
      for(const f of boundary){
        const j=old.F.get(key(f)).find(j=>!side.has(j));
        (outside.get(j)??outside.set(j,[]).get(j)).push(f);
      }
      for(const [j,faces]of outside)if(faces.length===2){
        const drop=new Set(faces.map(key));
        const newer=boundary.filter(f=>!drop.has(key(f))).concat(sets(T[j],3).filter(f=>!drop.has(key(f))));
        const test=stackedFill(newer);
        assert(test,'octahedral two-port flip must give a stacked boundary');
        side.add(j);boundary=newer;fill=test;absorbed=T[j];break;
      }
    }
    if(!fill)continue;
    const present=on=>on?.some(i=>!side.has(i));
    const caps=repairStackedFill(fill,boundary,f=>present(old.F.get(f)),e=>present(old.E.get(e)));
    assert(caps.length<side.size);
    const ports=new Set(boundary.map(key)),groups=caps.map(t=>new Set(sets(t,3).map(key).filter(f=>ports.has(f))));
    const capEdges=sets(caps.map((_,i)=>i),2).filter(([i,j])=>caps[i].filter(v=>caps[j].includes(v)).length===3);
    return {T:replay(T,old,[...side],caps,groups,capEdges),center,caps:caps.length,absorbed};
  }
  return null;
}
function reducePrism(T,old,targetH2Zero){
  for(const [center,on]of old.V)if(on.length===6){
    const boundary=on.map(i=>T[i].filter(v=>v!==center));
    const labels=[...new Set(boundary.flat())], edges=new Set(boundary.flatMap(t=>sets(t,2).map(key)));
    assert.equal(labels.length,5);
    const uv=sets(labels,2).find(e=>!edges.has(key(e)));
    const base=labels.filter(v=>!uv.includes(v)), hasTriangle=old.F.has(key(base));
    if(!hasTriangle&&!targetH2Zero)continue;
    const caps=hasTriangle?sets(base,2).map(e=>[...uv,...e]):uv.map(v=>[v,...base]);
    if(hasTriangle)assert(!old.E.has(key(uv)));
    const ports=new Set(boundary.map(key));
    const groups=caps.map(t=>new Set(sets(t,3).map(key).filter(f=>ports.has(f))));
    const U=replay(T,old,on,caps,groups);
    return {T:U,center,hasTriangle};
  }
  return null;
}
function reduceBowtie(T,old,survivingTags=null){
  const E=old.E;
  for(const [i,t]of T.entries())for(let j=1;j<4;j++){
    const ab=[t[0],t[j]],cd=t.filter((_,h)=>h!==0&&h!==j);
    const A=E.get(key(ab)),B=E.get(key(cd));
    if(A.length!==3||B.length!==3)continue;
    const p=[...new Set(A.flatMap(h=>T[h]))].find(x=>!t.includes(x));
    const q=[...new Set(B.flatMap(h=>T[h]))].find(x=>!t.includes(x));
    if(p===q||p===undefined||q===undefined)continue;
    const stable=e=>(survivingTags!==null&&(survivingTags.get(key(e))??0)<2)||old.edgeFaces.get(key(e)).filter(f=>
      sets(f.split(',').map(Number),2).every(h=>key(h)===key(e)||E.get(key(h)).length>=6)
    ).length<2;
    const arms=[[ab,cd,p,q],[cd,ab,q,p]];
    for(const [axis,fixed,up,down]of arms)if(stable(fixed)){
      const dropped=[...new Set([...A,...B])];
      assert.equal(dropped.length,5);
      const tets=fixed.flatMap(x=>[up,down].map(y=>[...axis,x,y]));
      const groups=tets.map(tet=>new Set(sets(tet,3).map(key).filter(f=>
        old.F.get(f)?.some(x=>dropped.includes(x))&&old.F.get(f)?.some(x=>!dropped.includes(x)))));
      assert(groups.every(g=>g.size===2));
      return {T:replay(T,old,dropped,tets,groups),axis,fixed,central:t};
    }
  }
  return null;
}
const targetH2Zero=process.argv[3]!=='--arbitrary-target';
const trace=[],leaves=[],pending=[T0];
let one4=0,two3=0,splits=0,sixSplits=0,bowties=0,prisms=0,stackedStars=0,octPairs=0,recognizedStacked=0;
while(pending.length){
  let T=pending.pop(),stuck=0;
  while(T.length>5){
    const old=build(T),{F,E,V}=old;
    if(process.env.MARKED_FORCE_PRISM){const p=reducePrism(T,old,targetH2Zero);if(p){T=p.T;prisms++;trace.push({prism:p.center,hasTriangle:p.hasTriangle});continue;}}
    if(process.env.MARKED_FORCE_RECOGNIZED_STACKED&&targetH2Zero){
      const s=reduceRecognizedStacked(T,old);
      if(s){T=s.T;recognizedStacked++;trace.push({recognizedStacked:s.center,caps:s.caps,star:s.star});continue;}
    }
    const octPair=reduceOctPair(T,old);
    if(octPair){T=octPair.T;octPairs++;trace.push({octPair:octPair.edge});continue;}
    if(process.env.MARKED_FORCE_STACKED&&targetH2Zero){
      const s=reduceStackedSix(T,old);
      if(s){T=s.T;stackedStars++;trace.push({stackedStar:s.center,caps:s.caps,absorbed:s.absorbed});continue;}
    }
    const stellar=[...V].find(([,on])=>on.length===4);
    if(stellar){
      const [v,on]=stellar,U=[...new Set(on.flatMap(i=>T[i]))].filter(w=>w!==v);
      assert.equal(U.length,4);
      T=replay(T,old,on,[U],[new Set(sets(U,3).map(key))]);one4++;trace.push({one4:v});continue;
    }
    const prism=reducePrism(T,old,targetH2Zero);
    if(prism){T=prism.T;prisms++;trace.push({prism:prism.center,hasTriangle:prism.hasTriangle});continue;}
    if(targetH2Zero){
      const s=reduceStackedSix(T,old);
      if(s){T=s.T;stackedStars++;trace.push({stackedStar:s.center,caps:s.caps,absorbed:s.absorbed});continue;}
    }
    if(targetH2Zero){
      const s=reduceRecognizedStacked(T,old);
      if(s){T=s.T;recognizedStacked++;trace.push({recognizedStacked:s.center,caps:s.caps,star:s.star});continue;}
    }
    if(process.env.MARKED_FORCE_BOWTIE){
      const b=reduceBowtie(T,old);
      if(b){T=b.T;bowties++;trace.push({bowtie:b.central,axis:b.axis,fixed:b.fixed});continue;}
    }
    if(process.env.MARKED_FORCE_SIX){
      const forced=splitRigid(T,old,false,targetH2Zero);
      if(forced){
        sixSplits++;trace.push({sixCut:forced.cut,parts:forced.parts.map(a=>a.length)});
        pending.push(...forced.parts);T=null;break;
      }
    }
    const result=check(T,targetH2Zero);
    if(result.provesUniqueIfH2Zero)break;
    const counts=new Map();
    for(const {tag}of result.shortTags)counts.set(tag,(counts.get(tag)??0)+1);
    const bowtie=reduceBowtie(T,old,counts);
    if(bowtie){T=bowtie.T;bowties++;trace.push({bowtie:bowtie.central,axis:bowtie.axis,fixed:bowtie.fixed});continue;}
    const split=splitFour(T,old);
    if(split){
      splits++;trace.push({fourCut:split.cap,parts:split.parts.map(a=>a.length)});
      pending.push(...split.parts);T=null;break;
    }
    const six=splitRigid(T,old,targetH2Zero,targetH2Zero);
    if(six){
      sixSplits++;trace.push({sixCut:six.cut,parts:six.parts.map(a=>a.length),repaired:six.repaired});
      pending.push(...six.parts);T=null;break;
    }
    if(!targetH2Zero){stuck=result.rounds.at(-1).rank;break;}
    const candidates=[...E].filter(([,on])=>on.length===3);
    let found=false;
    for(const [e,on]of candidates){
      const [u,v]=e.split(',').map(Number);
      const base=[...new Set(on.flatMap(i=>T[i]))].filter(w=>w!==u&&w!==v);
      assert.equal(base.length,3);
      if(F.has(key(base)))continue;
      const membrane=(counts.get(e)??0)>=2 ? smallMembrane(old,base,u,v) : 0;
      if((counts.get(e)??0)>=2 && !membrane)continue;
      const groups=[u,v].map(x=>new Set(sets(base,2).map(f=>key([...f,x]))));
      T=replay(T,old,on,[[u,...base],[v,...base]],groups);
      two3++;trace.push({two3:e,membrane});found=true;break;
    }
    if(!found){stuck=result.rounds.at(-1).rank;break;}
  }
  if(T)leaves.push({T,stuck});
}
const rank=Math.max(0,...leaves.map(l=>l.stuck));
if(process.env.MARKED_OUT)for(const [i,{T}]of leaves.entries())
  fs.writeFileSync(process.env.MARKED_OUT+(i?'.'+i:''),T.map(t=>t.join(' ')).join('\n')+'\n');
console.log(JSON.stringify({initial:T0.length,facets:leaves.reduce((s,l)=>s+l.T.length,0),
  one4,two3,splits,sixSplits,bowties,prisms,stackedStars,octPairs,recognizedStacked,targetH2Zero,rank,leaves:leaves.map(l=>({facets:l.T.length,rank:l.stuck})),trace}));
if(rank)process.exitCode=2;
