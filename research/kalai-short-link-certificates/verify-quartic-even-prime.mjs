// Finite certificate for an even comparison in the prime subquartic case.
// No search cutoff; labels are introduced in order of first occurrence.
import assert from 'node:assert/strict';
const E=(a,b)=>a<b?[a,b]:[b,a];
const k=(a,b)=>E(a,b).join(',');
const F=a=>[...a].sort((a,b)=>a-b).join(',');
const T=new Map();
for (const L of [4,5]) {
  function enumerate(P,n,known) {
    if (P.length<L) {
      const q=P.at(-1);
      for (let a=0;a<=n;++a) for (let b=a+1;b<=n;++b) {
        const f=F(new Set([...q,a,b]));
        if (f.split(',').length!==3 || known.has(f)) continue;
        known.add(f); enumerate([...P,[a,b]],Math.max(n,b+1),known); known.delete(f);
      }
      return;
    }
    const f=F(new Set([...P.at(-1),...P[0]]));
    if (f.split(',').length!==3 || known.has(f)) return;
    const fs=[...known,f].map(x=>x.split(',').map(Number));
    const order=[0,1], M=new Map(), S=new Set(), moving=[], ms=[];
    for (let i=0;i<L;++i) {
      const p=P[i],q=P[(i+1)%L],x=p.find(x=>!q.includes(x)),y=q.find(x=>!p.includes(x));
      const j=order.indexOf(x), id=k(x,y);
      order[j]=y; moving.push(j); ms.push(E(x,y)); M.set(id,E(x,y));
      if (S.has(id)) S.delete(id); else S.add(id);
    }
    if (!S.size || (order[0]!==0)!==Boolean(L%2)) return;
    for (let ev=1;ev<(1<<L);ev+=2) {
      let countEven=0;
      const edges=new Map(M);
      for (let i=0;i<L;++i) if ((ev>>i)&1) {
        ++countEven;
        const [a,b,c]=fs[i];
        for (const p of [[a,b],[a,c],[b,c]]) edges.set(k(...p),E(...p));
      }
      if (countEven>6-L) continue;
      for (let mask=0;mask<(1<<L);++mask) {
        const C=[0,0],G=new Map(edges),ctr=[];
        let parity=0;
        for (let i=0;i<L;++i) {
          if (i>0 && ((mask>>i)&1)) parity^=1;
          if ((mask>>i)&1) G.set(k(...P[i]),P[i]);
          if ((ev>>i)&1) { ++C[0];++C[1];parity^=1;ctr.push(2); }
          else { const j=moving[i]^parity; ++C[j]; ctr.push(j); }
        }
        if (mask&1) parity^=1;
        if (parity!==L%2 || Math.max(...C)>3 || tooLarge(G)) continue;
        const w={P,ev,mask,G:[...G.values()],C,fs,ms,ctr};
        T.set(JSON.stringify([P,[...G.keys()].sort(),ev,mask]),w);
      }
    }
  }
  enumerate([[0,1],[1,2]],3,new Set(['0,1,2']));
}
function tooLarge(G) {
  const d=new Map();
  for (const e of G.values()) for (const x of e) {
    const n=(d.get(x)??0)+1;
    if(n>4) return true;
    d.set(x,n);
  }
  return false;
}
function combineForward(w,s,rot) {
  const m=new Map(Array.from({length:3},(_,i)=>[i,(i+rot)%3]));
  const used=new Set(m.values()),todo=[...new Set(w.P.flat())].filter(x=>x>2),out=[];
  function rec(i) {
    if(i<todo.length) {
      const max=1+Math.max(s.next-1,...m.values());
      for(let j=0;j<=max;++j) if(!used.has(j)) { m.set(todo[i],j);used.add(j);rec(i+1);m.delete(todo[i]);used.delete(j); }
      return;
    }
    const faces=new Set(s.faces),req=s.req.map(q=>q.slice()),seq=[['0,1,2',true]];
    for(let i=1;i<w.fs.length;++i) {
      const A=w.fs[i].map(x=>m.get(x)),f=F(A),tag=k(...w.ms[i].map(x=>m.get(x))),even=Boolean((w.ev>>i)&1);
      if(faces.has(f)) return;
      faces.add(f);seq.push([f,even]);
      for(let j=0;j<3;++j) {
        const e=[j,(j+1)%3];
        if(A.includes(e[0])&&A.includes(e[1])&&(even||k(...e)!==tag)){
          req[j].push([f,even]);
          if(req[j].length+req[j].filter(q=>q[1]).length>6) return;
        }
      }
    }
    const G=new Map(s.G);
    for (const e of w.G) {const [a,b]=e.map(x=>m.get(x));G.set(k(a,b),E(a,b));}
    if(tooLarge(G))return;
    out.push({faces,G,next:1+Math.max(s.next-1,...m.values()),W:[...s.W,{map:[...m],w}],req,groups:[...s.groups,seq]});
  }
  rec(0);return out;
}
function forcedTetrahedra(faces,n) {
  const result=[];
  for(let a=0;a<n;++a)for(let b=a+1;b<n;++b)for(let c=b+1;c<n;++c)for(let d=c+1;d<n;++d) {
    const q=[a,b,c,d],fs=q.map((_,i)=>F(q.filter((_,j)=>i!==j)));
    if(fs.every(f=>faces.has(f)))result.push({q,fs});
  }
  return result;
}
function forwardPrime(s) {
  const tet=forcedTetrahedra(s.faces,s.next);
  if (s.next===5 && tet.length===5) return false;
  if (tet.some(({fs})=>s.groups.some(g=>{
    const p=g.flatMap(([a],i)=>fs.includes(a)?[i]:[]);
    return p.length>=3 || (p.length===2 && ![1,g.length-1].includes(p[1]-p[0]));
  }))) return false;
  return !tet.some(({fs})=>s.req.some(g=>fs.filter(t=>g.some(([p])=>t===p)).length>=3));
}
function reverseOptions(s,j) {
  const a=j,b=(j+1)%3,c=(j+2)%3,H=s.G;
  const known=new Map([['0,1,2',[true,'']]]);
  for (const {map,w} of s.W) {
    const m=new Map(map);
    for(let i=1;i<w.fs.length;++i)
      known.set(F(w.fs[i].map(x=>m.get(x))),[Boolean((w.ev>>i)&1),k(...w.ms[i].map(x=>m.get(x)))]);
  }
  const required=new Set(s.req[j].map(([t])=>t)),U=[];
  for(const w of T.values()) {
    const src=[c];
    function rec(i) {
      if(i===w.P.length) {
        if([...required].every(f=>src.some(x=>F([a,b,x])===f)))U.push({w,src:[...src]});
        return;
      }
      const even=w.ctr[i]===2, center=w.ctr[i]===0?b:a;
      for(let x=3;x<s.next;++x) {
        if(src.includes(x))continue;
        if(even?(!H.has(k(a,x))||!H.has(k(b,x))):!H.has(k(center,x)))continue;
        const f=F([a,b,x]);
        if(known.has(f)) {
          const [e,tag]=known.get(f);
          if(e!==even||(!even&&tag!==k(center,x)))continue;
        }
        src.push(x);rec(i+1);src.pop();
      }
    }
    rec(1);
  }
  return U;
}
const runInverse = ({s,r})=>{const K=new Map();for(let j=0;j<3;j++){const {map,w}=s.W[j],m=new Map(map);for(let i=1;i<w.fs.length;i++){const a=F(w.fs[i].map(x=>m.get(x))),ctr=w.ctr[i];K.set(a,{edge:[j,(j+1)%3],ctr:ctr===2?-1:(j+ctr)%3});}}
function embed({w,src},j,p){const a=j,b=(j+1)%3,c=(j+2)%3,m=new Map([[0,b],[1,a],[2,c]]),u=new Set(m.values()),todos=[...new Set(w.P.flat())].filter(x=>x>2),out=[];
function go(i){if(i<todos.length){let n=1+Math.max(p.next-1,...m.values());for(let x=0;x<=n;x++)if(!u.has(x)){m.set(todos[i],x);u.add(x);go(i+1);u.delete(x);m.delete(todos[i]);}return;}
const TF=new Map(p.TF),OF=new Map(p.OF),group=['0,1,2'];for(let i=1;i<w.fs.length;i++){const tr=F([a,b,src[i]]),o=w.fs[i].map(x=>m.get(x)),ot=F(o),z=K.get(tr);if(TF.has(tr)&&TF.get(tr)!==ot||OF.has(ot)&&OF.get(ot)!==tr)return;if(z){if(!z.edge.every(x=>o.includes(x)))return;const end=o.find(v=>!z.edge.includes(v));if(end<3)return;if(z.ctr!==-1&&k(z.ctr,end)!==k(...w.ms[i].map(v=>m.get(v))))return;}TF.set(tr,ot);OF.set(ot,tr);group.push(ot);}
const G=new Map(p.G);for(const e of w.G){const [x,y]=e.map(v=>m.get(v));G.set(k(x,y),E(x,y));}let d={};for(const e of G.values())for(const x of e)if((d[x]=(d[x]??0)+1)>4)return;
let n=1+Math.max(p.next-1,...m.values()),groups=[...p.groups,group];let tet=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){let q=[a,b,c,d],fs=q.map((_,i)=>F(q.filter((_,j)=>i!==j)));if(!fs.every(f=>OF.has(f)))continue;tet++;if(groups.some(g=>{let ix=g.flatMap((x,h)=>fs.includes(x)?[h]:[]);return ix.length>2||(ix.length===2&&![1,g.length-1].includes(ix[1]-ix[0]));}))return;}
if(n===5&&tet===5)return;out.push({TF,OF,G,groups,next:n,W:[...p.W,{m:[...m],src,w}]});}go(0);return out;}
let p=[{TF:new Map([["0,1,2","0,1,2"]]),OF:new Map([["0,1,2","0,1,2"]]),G:new Map(),groups:[],next:3,W:[]}], bad=null;for(let i=0;i<3;i++){p=p.flatMap(a=>r[i].flatMap(w=>embed(w,i,a)));if(!p.length){bad=i;break;}}return{p,bad};};
assert.equal(T.size,54);
let states=[{faces:new Set(['0,1,2']),G:new Map(),next:3,W:[],req:Array.from({length:3},()=>[['0,1,2',true]]),groups:[]}];
const levels=[];
for(let i=0;i<3;++i){states=states.flatMap(s=>[...T.values()].flatMap(w=>combineForward(w,s,i)));levels.push(states.length);}
assert.deepEqual(levels,[54,2004,11928]);
states=states.filter(forwardPrime);
assert.equal(states.length,1136);
let joint=0, survivingForward=0;
const blockers={};
for(const s of states) {
  for(let x=0;x<3;++x)assert.equal([...s.G.values()].filter(e=>e.includes(x)).length,4);
  const r=Array.from({length:3},(_,j)=>reverseOptions(s,j));
  const result=runInverse({s,r});
  if(!result.p.length){blockers[result.bad]=(blockers[result.bad]??0)+1;continue;}
  ++survivingForward;
  for(const p of result.p) {
    ++joint;
    const tet=forcedTetrahedra(new Set(p.OF.values()),s.next);
    assert(tet.filter(({fs})=>fs.includes('0,1,2')).length>=3);
  }
}
assert.deepEqual(blockers,{0:772,1:254,2:107});
assert.equal(survivingForward,3);
assert.equal(joint,4);
console.log(JSON.stringify({levels,primeForward:states.length,blockers,survivingForward,joint,allFailThinness:true}));
