// Verify one transport outcome by necessary conditions on individual vertex stars.
import fs from "node:fs";
import { mutuallySupported } from "./star-support.mjs";
const verifyUnit=(G,E,Z,branch,shortMax)=>{let N=G.length,adj=Array.from({length:4*N},()=>new Set),D=[],lookup=new Map,K=[];let pair=(i,j)=>Math.min(i,j)+"/"+Math.max(i,j),corner=(i,j)=>4*i+G[i].indexOf(j),bind=(x,y)=>{adj[x].add(y);adj[y].add(x);};for(let[i,g]of G.entries()){if(g.length!==4||new Set(g).size!==4||g.includes(i)||g.some(j=>!G[j]?.includes(i)))throw "invalid graph";for(let j=0;j<4;j++)for(let k=j+1;k<4;k++)D.push([4*i+j,4*i+k]);}
for(let {A,B}of E){let i=Math.floor(A[0]/4),j=Math.floor(B[0]/4);let x=corner(i,j),y=corner(j,i);if(i>=j||!G[i].includes(j)||new Set(A).size!==3||new Set(B).size!==3||A.some(a=>Math.floor(a/4)!==i||a===x)||B.some(b=>Math.floor(b/4)!==j||b===y))throw "invalid edge";let k=pair(i,j);if(lookup.has(k))throw "duplicate edge";lookup.set(k,{A,B,P:[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]});for(let q=0;q<4;q++)D.push([x,4*j+q],[4*i+q,y]);}if(lookup.size!==2*N)throw "incomplete";
let C=0;for(let s=0;s<N;s++)(function rec(P){let t=P.at(-1);for(let v of G[t]){if(v===s&&P.length>=3&&P[1]<t){let n=P.length;for(let i=0;i<n;i++)for(let j=i+2;j<n;j++)if(!(i===0&&j===n-1)&&G[P[i]].includes(P[j]))return;C++;for(let i=0;i<n;i++){let a=P[i],b=P[(i+1)%n],u=corner(a,P[(i+n-1)%n]),v=corner(b,P[(i+2)%n]);if(a>b){[a,b]=[b,a];[u,v]=[v,u];}let e=lookup.get(pair(a,b));e.P=e.P.filter(f=>e.B[f[e.A.indexOf(u)]]===v);}}else if(v>s&&P.length<shortMax&&!P.includes(v))rec([...P,v]);}})([s]);
let R=[];function common(e){if(e.P.length===0)throw "no candidates";e.A.forEach((a,i)=>{if(e.P.every(f=>f[i]===e.P[0][i]))bind(a,e.B[e.P[0][i]]);});}for(let r of lookup.values()){common(r);if(r.P.length>1)R.push(r);}
for(let {q,p,z} of Z.unit){let r=R[q],id=r?.P.findIndex(f=>f.join()===p.join())??-1;if(id<0||!D[z])throw "bad reject";let [x,y]=D[z],extra=new Map();for(let i=0;i<3;i++){let a=r.A[i],b=r.B[p[i]];if(!extra.has(a))extra.set(a,[]);if(!extra.has(b))extra.set(b,[]);extra.get(a).push(b);extra.get(b).push(a);}let path=[x],seen=new Set(path);for(let t of path){if(seen.has(y))break;for(let u of [...adj[t],...extra.get(t)??[]])if(!seen.has(u)){seen.add(u);path.push(u);}}if(!seen.has(y))throw "no conflict";r.P.splice(id,1);common(r);}
let groups=new Int32Array(4*N).fill(-1);for(let s=0;s<groups.length;s++)if(groups[s]<0){groups[s]=s;let q=[s];for(let t of q)for(let u of adj[t])if(groups[u]<0){groups[u]=s;q.push(u);}}
for(const r of lookup.values())if(!r.P.some(p=>p.every((x,i)=>x===i)))throw Error("Reference transport rejected");
let result={cycles:C,records:Z.unit.length,classes:new Set(groups).size,residual:R.filter(r=>r.P.length>1).length};if(branch){let u=x=>{while(branch.base[x]!==x)x=branch.base[x];return x;};let M=new Map;for(let i=0;i<groups.length;i++){if(M.has(groups[i])&&M.get(groups[i])!==u(i))throw "base differs";M.set(groups[i],u(i));}if(new Set(M.values()).size!==M.size)throw "base coarser";let DK=new Set(D.map(([x,y])=>[u(x),u(y)].sort((a,b)=>a-b).join()));for(let {Q} of branch.cert)for(let d of Q)if(!DK.has([...d].sort((a,b)=>a-b).join()))throw "unknown forbidden pair";let live=new Map(R.filter(r=>r.P.length>1).map(r=>[r.A.join(),r])),covered=new Set;for(let {c}of branch.cert)for(let r of c){let a=r.A.join(),x=live.get(a);if(!x||x.B.join()!==r.B.join()||JSON.stringify(x.P)!==JSON.stringify(r.P)||covered.has(a))throw "residual differs";covered.add(a);}if(covered.size!==live.size)throw "missing residual";result.branchInputChecked=true;}return result;};

const input=process.argv[2];
if(!input)throw Error("Usage: node verify-stars.mjs certificate.json [published-facets.dat]");
const {graph:h,unit,branch:b}=JSON.parse(fs.readFileSync(input,"utf8"));
const shortMax=h.shortMax??5;
if(!Number.isInteger(shortMax)||shortMax<2||shortMax>5)throw Error("Unsupported short-cycle limit");
const initial=verifyUnit(h.G,h.E,{unit},b,shortMax);
const ref=b.base.slice();
function root(P,x){let ttl=P.length;while(P[x]!==x){if(!ttl--)throw Error("Invalid parent cycle");x=P[x];}return x;}
for(let {A,B}of h.E)for(let i=0;i<3;i++)ref[root(ref,A[i])]=root(ref,B[i]);
const refFacets=h.G.map((_,i)=>[0,1,2,3].map(j=>root(ref,4*i+j))),ridge=new Map;
for(let [i,t]of refFacets.entries()){if(new Set(t).size!==4)throw Error("Invalid reference facet");for(let j=0;j<4;j++){let k=t.filter((_,i)=>i!==j).sort((a,b)=>a-b).join();(ridge.get(k)??ridge.set(k,[]).get(k)).push(i);}}
for(let v of ridge.values())if(v.length!==2||!h.G[v[0]].includes(v[1]))throw Error("Reference ridge mismatch");
const refData=process.argv.slice(3).find(x=>!x.startsWith("--"));
if(refData){const P=fs.readFileSync(refData,"utf8").split("\n").filter(l=>/^\s*\d+\s+\d+\s+\d+\s+\d+\s*$/.test(l)).map(l=>l.trim().split(/\s+/).map(Number));if(P.length!==refFacets.length)throw Error("Source facet count");const M=new Map,N=new Map;for(let [i,t]of refFacets.entries())for(let j=0;j<4;j++){let a=t[j],b=P[i][j];if(M.has(a)&&M.get(a)!==b||N.has(b)&&N.get(b)!==a)throw Error("Published facets do not match");M.set(a,b);N.set(b,a);}}
function stars(R,U,D){
  const all=U.slice(), faceGroups=[];
  for(const {A,B,P} of R){
    const aa=A.map(x=>root(U,x)),bb=B.map(x=>root(U,x));faceGroups.push({aa,bb,P});
    for(const p of P)for(let i=0;i<3;i++)all[root(all,aa[i])]=root(all,bb[p[i]]);
  }
  const groups=new Map(), cases=new Map();
  for(const [i,{aa,bb}]of faceGroups.entries())for(const c of [...aa,...bb]){
    const x=root(all,c);
    (groups.get(x)??groups.set(x,new Set()).get(x)).add(c);
    (cases.get(x)??cases.set(x,new Set()).get(x)).add(i);
  }
  const res={graphSizes:{},valid:0,withMoves:0,nodes:0,details:[],filters:{},retained:[]};
  const labels=h.G.map((_,i)=>[0,1,2,3].map(j=>root(U,4*i+j)));
  function count(V,omit=null){
    const seed=[...V].find(x=>!omit||!omit.has(x));
    if(seed===undefined)return 0;
    const todo=[seed],seen=new Set(todo);
    for(const x of todo)for(const y of h.G[x])
      if(V.has(y)&&(!omit||!omit.has(y))&&!seen.has(y)){seen.add(y);todo.push(y);}
    return todo.length;
  }
  function topology(a,ix){
    const A=new Set(),B=new Set();
    for(const [i,l] of labels.entries()){
      const n=l.filter(x=>a[ix.get(x)]===1).length;
      if(n>1)return 'repeatedFacet';
      (n?A:B).add(i);
    }
    if(count(A)!==A.size)return 'disconnected';
    if([...A].some(i=>h.G[i].filter(j=>A.has(j)).length!==3))return 'notCubic';
    if(count(B)!==B.size)return 'separating';
    // A spherical vertex link has 3-connected cubic dual.
    const v=[...A];
    for(let i=0;i<v.length;++i)for(let j=i+1;j<v.length;++j)
      if(count(A,new Set([v[i],v[j]]))!==v.length-2)return 'cutPair';
    return 'survives';
  }

  const ridgeIndex=new Map(h.E.map(e=>{
    const i=Math.floor(e.A[0]/4),j=Math.floor(e.B[0]/4);
    return [Math.min(i,j)+','+Math.max(i,j),e];
  }));
  const residualIndex=new Map(R.map((e,i)=>[e.A.join(','),i]));
  function peripheralConflict(values,ix){
    const vertices=h.G.flatMap((_,i)=>labels[i].some(x=>values[ix.get(x)]===1)?[i]:[]);
    const V=new Set(vertices), adj=h.G.map(row=>row.filter(x=>V.has(x)));
    const P=R.map(e=>e.P.filter(p=>e.A.every((x,j)=>
      (values[ix.get(root(U,x))]===1)===(values[ix.get(root(U,e.B[p[j]]))]===1))));
    const angle=(a,b,x,y)=>{
      const e=ridgeIndex.get(Math.min(a,b)+','+Math.max(a,b));
      if(a>b)[x,y]=[y,x];
      const j=e.A.indexOf(x), t=residualIndex.get(e.A.join(','));
      if(t===undefined)return e.B[j]!==y;
      P[t]=P[t].filter(p=>e.B[p[j]]===y);
      return P[t].length===0;
    };
    const limit=10;
    let bad=false;
    for(const start of V){
      (function visit(path){
        if(bad)return;
        const m=path.length,last=path.at(-1);
        if(m>=3&&adj[last].includes(start)){
          if(path[1]>last)return;
          const omit=new Set(path);
          if(count(V,omit)!==V.size-m)return;
          for(let i=0;i<m;++i){
            const a=path[i],b=path[(i+1)%m];
            const x=4*a+h.G[a].indexOf(path[(i+m-1)%m]);
            const y=4*b+h.G[b].indexOf(path[(i+2)%m]);
            if(angle(a,b,x,y)){bad=true;return;}
          }
          return;
        }
        if(m>=limit)return;
        for(const next of adj[last]){
          if(next<=start||path.includes(next))continue;
          if(path.slice(1,-1).some(v=>adj[v].includes(next)))continue;
          visit([...path,next]);
        }
      })([start]);
      if(bad)return true;
    }
    const base=U.slice();
    for(const [i,{A,B}]of R.entries()){
      for(let j=0;j<3;++j)if(P[i].every(p=>p[j]===P[i][0][j]))
        base[root(base,A[j])]=root(base,B[P[i][0][j]]);
    }
    return D.some(([x,y])=>root(base,x)===root(base,y));
  }

  for(const [x,V]of groups){
    const n=V.size, ix=new Map([...V].map((v,i)=>[v,i])), cons=[];
    for(const i of cases.get(x)){
      const {aa,bb,P}=faceGroups[i], cols=[...new Set([...aa,...bb])].filter(c=>ix.has(c)), allowed=new Map();
      for(const p of P)for(let j=-1;j<3;j++){
        const mark=j<0?new Set():new Set([aa[j],bb[p[j]]]);
        if([...mark].some(x=>!ix.has(x)))continue;
        if(j>=0&&(aa.some((c,h)=>mark.has(c)!==(h===j))||bb.some((c,h)=>mark.has(c)!==(h===p[j]))))continue;
        const w=cols.map(x=>+mark.has(x));allowed.set(w.join(''),w);
      }
      cons.push({rows:[...allowed.values()],cols:cols.map(c=>ix.get(c)),face:i});
    }
    for(const [a,b] of D){
      const i=ix.get(root(U,a)),j=ix.get(root(U,b));
      if(i!==undefined&&j!==undefined)cons.push({rows:[[0,0],[0,1],[1,0]],cols:[i,j]});
    }
    const adj=Array.from({length:n},()=>[]);
    for(const [i,{cols}]of cons.entries())for(const j of cols)adj[j].push(i);
    let valid=0, moved=0, nodes=0;
    function recurse(a, q){
      ++nodes;
      for(let i=0;i<q.length;i++){
        const con=cons[q[i]], poss=con.rows.filter(r=>con.cols.every((j,k)=>a[j]<0||a[j]===r[k]));
        if(!poss.length)return;
        for(const [k,j] of con.cols.entries())if(a[j]<0&&poss.every(r=>r[k]===poss[0][k])){
          a[j]=poss[0][k];q.push(...adj[j]);
        }
      }
      let m=-1;
      for(const [j,v]of a.entries())if(v<0&&(m<0||adj[j].length>adj[m].length))m=j;
      if(m>=0){const b=a.slice();a[m]=0;b[m]=1;recurse(a,[...adj[m]]);recurse(b,[...adj[m]]);return;}
      if(!a.some(v=>v===1))return;
      ++valid;
      let changes=false;
      for(const c of cons){
        if(c.face===undefined)continue;
        const {aa,bb}=faceGroups[c.face];
        const i=aa.findIndex(x=>a[ix.get(x)]===1), j=bb.findIndex(x=>a[ix.get(x)]===1);
        if(i>=0&&j>=0&&i!==j){changes=true;break;}
      }
      if(changes){
        let mode=process.argv.includes('--local-only')?'survives':topology(a,ix);
        if(mode==='survives'&&process.argv.includes('--peripheral')&&peripheralConflict(a,ix))mode='peripheralConflict';
        res.filters[mode]=(res.filters[mode]??0)+1;
        if(mode==='survives'){
          ++moved;
          if(process.argv.includes('--mutual'))res.retained.push(labels.flatMap((row,i)=>
            row.flatMap((x,j)=>a[ix.get(x)]===1?[4*i+j]:[])));
        }
      }
    }
    recurse(new Int8Array(n).fill(-1),Array.from({length:cons.length},(_,i)=>i));
    res.graphSizes[n]=(res.graphSizes[n]??0)+1;
    res.nodes+=nodes;res.valid+=valid;res.withMoves+=moved;
    if(moved||n>22)res.details.push({n,valid,moved,nodes});
  }
  return res;
}


const U=b.base.slice(),D=b.cert.flatMap(({Q})=>Q);
const R=b.cert.flatMap(x=>x.c);
const certificate=stars(R,U,D);
if(certificate.retained.length){
  certificate.mutual=mutuallySupported(certificate.retained,h.G,refFacets);
  certificate.withMoves=certificate.mutual.surviving;
}
delete certificate.retained;
console.log(JSON.stringify({initial,certificate,facets:refFacets.length,vertices:new Set(refFacets.flat()).size,referenceCompared:!!refData}));
if(certificate.withMoves!==0&&!process.argv.includes("--report"))throw Error("Candidate vertex star permits a changed transport");
