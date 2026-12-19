import {pathToFileURL} from 'node:url';
import fs from 'node:fs';
import assert from 'node:assert/strict';
const K=a=>a.slice().sort((x,y)=>x-y).join(',');
const C=(a,n)=>n===0?[[]]:a.flatMap((v,i)=>C(a.slice(i+1),n-1).map(q=>[v,...q]));
export function prepare(T){
assert(T.every(t=>new Set(t).size===4));
assert.equal(new Set(T.map(K)).size,T.length);
const F=new Map(),E=new Map;
for(const [i,t] of T.entries()) {
 for(let j=0;j<4;j++){
  const f=t.filter((_,k)=>k!==j),h=K(f);
  if(!F.has(h))F.set(h,[]);F.get(h).push([i,j]);
 }
 for(const e of C(t,2)){const k=K(e);E.set(k,(E.get(k)??0)+1);}
}
const P=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const D=[];
for(const q of F.values()){
 assert.equal(q.length,2);
 const [[a,i],[b,j]]=q;
 const pa=[0,1,2,3].filter(u=>u!==i), va=pa.map(s=>T[a][s]),pb=va.map(v=>T[b].indexOf(v));
 assert(pb.every(v=>v>=0&&v!==j));
 const short=C([0,1,2],2).filter(e=>E.get(K(e.map(v=>va[v])))<=5);
 const perms=P.filter(p=>short.every(e=>K(e)===K(e.map(v=>p[v]))));
 D.push({a,b,pa,pb,perms});
}

return D;
}
export function edgeWords(T,D){
 const E=new Map;for(const [i,t]of T.entries())for(const e of C(t,2)){const k=K(e);if(!E.has(k))E.set(k,{ts:[],fs:[]});E.get(k).ts.push(i);}
 for(const [j,d]of D.entries())for(const e of C(d.pa.map(i=>T[d.a][i]),2))E.get(K(e)).fs.push(j);
 const dom=D.map(d=>(1<<d.perms.length)-1), rounds=[];let stats={tables:0,total:0,tests:0,max:0};
 const tables=[];
 for(const [e,Q]of E){
  if(Q.fs.every(j=>D[j].perms.length===1))continue;
  const key=new Map(Q.ts.map((i,j)=>[i,j])),n=Q.ts.length;
  assert(n===Q.fs.length);
  const P=Array.from({length:4*n},(_,i)=>i), root=(P,i)=>P[i]===i?i:root(P,P[i]);
  const order=Q.fs.slice().sort((i,j)=>D[i].perms.length-D[j].perms.length), tube=[];
  const g=new Set(Q.fs.map(j=>K([D[j].a,D[j].b])));
  function rec(P,I,i){
   if(i===order.length){
    stats.tests++;
    const T=Q.ts.map((t,j)=>[0,1,2,3].map(s=>root(P,4*j+s)));
    for(let a=0;a<n;a++)for(let b=0;b<a;b++){
      const d=T[a].filter(x=>T[b].includes(x)).length;
      if(g.has(K([Q.ts[a],Q.ts[b]]))?d!==3:d>=3)return;
    }
    tube.push(I);return;
   }
   const d=D[order[i]], a=4*key.get(d.a),b=4*key.get(d.b);
   for(const [j,p] of d.perms.entries()){
    const R=P.slice();for(let s=0;s<3;s++)R[root(R,a+d.pa[s])]=root(R,b+d.pb[p[s]]);
    let valid=true;for(let s=0;s<n;s++)if(new Set([0,1,2,3].map(k=>root(R,4*s+k))).size!==4){valid=false;break;}
    if(valid)rec(R,I.concat(j),i+1);
   }
  }
  rec(P,[],0);assert(tube.length);stats.tables++;stats.total+=tube.length;stats.max=Math.max(stats.max,tube.length);tables.push({e,order,tube});
 }
 function peel(dom,assume=null){
  let loop=0,records=[];
  if(assume){const[i,j]=assume;dom[i]=1<<j;}
  while(true){
   let change=0;loop++;
   for(const {order,tube,e}of tables){
    const mask=Array(order.length).fill(0);
    for(const I of tube)if(I.every((x,j)=>dom[order[j]]&(1<<x)))I.forEach((x,j)=>mask[j]|=1<<x);
    if(!mask[0])return {good:false,loop,e,records};
    for(const [j,m]of mask.entries())if(m!==dom[order[j]]){change++;dom[order[j]]=m;}
   }
   records.push({change,active:dom.filter(m=>(m&(m-1))!==0).length});
   if(!change)return {good:true,loop,records,dom};
  }
 }
 return {tables,peel,dom,stats};
}

if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
const T=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(row=>row.trim().split(/\s+/).map(Number).sort((a,b)=>a-b));
const D=prepare(T);
const a=edgeWords(T,D),o=a.peel(a.dom.slice());
assert(o.good);
const provesUnique=o.dom.every(x=>x===1);
console.log(JSON.stringify({facets:T.length,rounds:o.records,provesUnique,...a.stats}));
if(!provesUnique)process.exit(2);
}
