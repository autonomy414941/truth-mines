// Finite necessary check: a shared swap face that is a partner triangle in both spheres.
import assert from 'node:assert/strict';
const Ee=(a,b)=>a<b?[a,b]:[b,a],k=(a,b)=>Ee(a,b).join(','),F=a=>[...a].sort((a,b)=>a-b).join(',');
const words=new Map();
for(const L of [4,5]){
function f(P,n,faces){
  if(P.length<L){
    const q=P.at(-1);
    for(let a=0;a<=n;a++)for(let b=a+1;b<=n;b++){
      const t=F(new Set([...q,a,b]));
      if(t.split(',').length!==3||faces.has(t))continue;
      faces.add(t);f([...P,[a,b]],Math.max(n,b+1),faces);faces.delete(t);
    }
    return;
  }
  const t=F(new Set([...P.at(-1),...P[0]]));if(t.split(',').length!==3||faces.has(t))return;
  const fs=[...faces,t].map(a=>a.split(',').map(Number)),ord=[0,2],M=new Map(),S=new Set(),moving=[],ms=[];
  for(let i=0;i<L;i++){
    const p=P[i],q=P[(i+1)%L],x=p.find(x=>!q.includes(x)),y=q.find(x=>!p.includes(x)),j=ord.indexOf(x),id=k(x,y);
    ord[j]=y;moving.push(j);ms.push(Ee(x,y));M.set(id,Ee(x,y));
    if(S.has(id))S.delete(id);else S.add(id);
  }
  if(!S.size||(ord[0]!==0)!==Boolean(L%2))return;
  for(let mask=0;mask<1<<L;mask++){
    const C=[0,0],G=new Map(M),cent=[];let p=0;
    for(let i=0;i<L;i++){
      if(i>0&&(mask>>i&1))p^=1;
      if(mask>>i&1)G.set(k(...P[i]),P[i]);
      cent.push(p^moving[i]);++C[cent[i]];
    }
    if(mask&1)p^=1;
    if(p!==L%2||C[0]>3||C[1]>2||tooLarge(G))continue;
    words.set(JSON.stringify([P,mask]),{P,mask,C,G:[...G.values()],fs,ms,cent});
  }
}
f([[0,2],[1,2]],3,new Set(['0,1,2']));
}
const T=[...words.values()];
function tooLarge(G){
  const D=new Map();
  for(const e of G.values())for(const x of e){
    const n=(D.get(x)??0)+1;if(n>4)return true;D.set(x,n);
  }
  return false;
}
function forced(all,n){
  const faces=new Set(all),out=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
    const q=[a,b,c,d],fs=q.map((_,i)=>F(q.filter((_,j)=>i!==j)));if(fs.every(t=>faces.has(t)))out.push(fs);
  }
  return out;
}
function missesOrder(fs,g){
  const p=g.flatMap((t,i)=>fs.includes(t)?[i]:[]);
  return p.length>2||(p.length===2&&![1,g.length-1].includes(p[1]-p[0]));
}
const forward=[];
for(const a of T){
  const fa=new Set(a.fs.slice(1).map(F)),Ga=new Map(a.G.map(e=>[k(...e),e]));
  for(const b of T){
    const map=new Map([[0,1],[1,0],[2,2]]),used=new Set(map.values()),todo=[...new Set(b.P.flat())].filter(x=>x>2);
    function place(i){
      if(i<todo.length){
        const cap=1+Math.max(...a.P.flat(),...map.values());
        for(let x=0;x<=cap;x++)if(!used.has(x)){map.set(todo[i],x);used.add(x);place(i+1);map.delete(todo[i]);used.delete(x);}
        return;
      }
      const fb=b.fs.slice(1).map(q=>F(q.map(x=>map.get(x))));
      if(fb.some(x=>fa.has(x)))return;
      const G=new Map(Ga);
      for(const e of b.G){const [x,y]=e.map(q=>map.get(q));G.set(k(x,y),Ee(x,y));}
      if(tooLarge(G))return;
      const all=['0,1,2',...fa,...fb],n=1+Math.max(...a.P.flat(),...map.values());
      if(forced(all,n).some(t=>missesOrder(t,['0,1,2',...fa])||missesOrder(t,['0,1,2',...fb])))return;
      forward.push({a,b,map:[...map],G:[...G.values()],all});
    }
    place(0);
  }
}
const analyze=function analyze(s,cap=Infinity){
const targetBase=new Map(s.G.map(e=>[k(...e),e]));targetBase.set("0,2",[0,2]);targetBase.set("1,2",[1,2]);const countD=G=>{let D={};for(const e of G.values())for(const x of e)if((D[x]=(D[x]??0)+1)>4)return false;return true;};if(!countD(targetBase))return null;
const KN=new Map([['0,1,2',{tag:'0,1',old:undefined}]]);for(const [j,w] of [s.a,s.b].entries()){const m=j===0?new Map(w.P.flat().map(x=>[x,x])):new Map(s.map);for(let i=1;i<w.fs.length;i++){const x=F(w.fs[i].map(x=>m.get(x))),tag=k(...w.ms[i].map(x=>m.get(x)));KN.set(x,{tag,old:[j,2],center:w.cent[i]===0?j:2});}}
const req=Array.from({length:2},(_,j)=>[...KN].filter(([f,{tag}])=>f.split(',').map(Number).includes(j)&&f.split(',').map(Number).includes(2)&&tag!==k(j,2)).map(([f])=>f));
const knownTargetN=1+Math.max(...s.all.flatMap(f=>f.split(',').map(Number)));
function reverseChoices(j,p){const out=[];for(const w of T){const a=j,b=2,c=1-j,src=[c];
function go(i,G,n){if(i===w.P.length){if(req[j].some(f=>!src.some(x=>F([a,b,x])===f)))return;out.push({w,src:[...src],G,n});return;}
const ce=w.cent[i]===0?a:b;
for(let x=3;x<=n;x++){if(src.includes(x))continue;const f=F([a,b,x]),tag=k(ce,x);if(KN.has(f)&&KN.get(f).tag!==tag)continue;
const G2=new Map(G);G2.set(tag,Ee(ce,x));if(!countD(G2))continue;
src.push(x);go(i+1,G2,Math.max(n,x+1));src.pop();}}go(1,p.G1,p.n1);}return out;}
function embed(j,node,{w,src,G,n}){const M=new Map([[0,j],[1,1-j],[2,2]]),u=new Set(M.values()),vs=[...new Set(w.P.flat())].filter(x=>x>2),out=[];
function recurse(i){if(i<vs.length){let n=1+Math.max(node.n2-1,...M.values());for(let x=0;x<=n;x++)if(!u.has(x)){M.set(vs[i],x);u.add(x);recurse(i+1);u.delete(x);M.delete(vs[i]);}return;}
const f=new Map(node.TF),o=new Map(node.OF),group=['0,1,2'];for(let i=1;i<w.fs.length;i++){const target=F([j,2,src[i]]),old=w.fs[i].map(v=>M.get(v)),ot=F(old),d=KN.get(target);
if(f.has(target)&&f.get(target)!==ot||o.has(ot)&&o.get(ot)!==target)return;
if(d?.old){if(!d.old.every(v=>old.includes(v)))return;const extra=old.find(x=>!d.old.includes(x));if(extra<3||k(d.center,extra)!==k(...w.ms[i].map(v=>M.get(v))))return;}
f.set(target,ot);o.set(ot,target);group.push(ot);}
const G2=new Map(node.G2);for(const e of w.G){let [x,y]=e.map(v=>M.get(v));G2.set(k(x,y),Ee(x,y));}if(!countD(G2))return;out.push({G1:G,G2,n1:n,n2:1+Math.max(node.n2-1,...M.values()),TF:f,OF:o,groups:[...node.groups,group],W:[...node.W,{w,src,M:[...M]}]});}
recurse(0);return out;}
let Q=[{G1:targetBase,G2:new Map([["0,1",[0,1]],["0,2",[0,2]],["1,2",[1,2]]]),n1:knownTargetN,n2:3,TF:new Map([["0,1,2","0,1,2"]]),OF:new Map([["0,1,2","0,1,2"]]),groups:[],W:[]}];
for(let i=0;i<2;i++){Q=Q.flatMap(p=>reverseChoices(i,p).flatMap(r=>embed(i,p,r)));if(!Q.length)return{i,Q};if(Q.length>cap)return{i,Q};}
return{i:2,Q};};
assert.equal(T.length,42);
assert.equal(forward.length,718);
const counts={},filtered=[];
for(const s of forward){
  const res=analyze(s), key=res?res.i:'degree';
  counts[key]=(counts[key]??0)+1;
  if(res?.i!==2)continue;
  for(const p of res.Q)filtered.push({s,p});
}
assert.deepEqual(counts,{degree:414,0:238,1:64,2:2});
assert.equal(filtered.length,4);
for(const {s,p} of filtered){
   const tet=forced([...p.TF.keys(),...s.all],p.n1);
   const g=p.W.map((w,j)=>w.src.map(x=>F([j,2,x])));
   assert(tet.some(t=>g.some(word=>missesOrder(t,word))));
}
console.log(JSON.stringify({forward:forward.length,counts,reversed:filtered.length,allFailLinkOrder:true}));
