import fs from "node:fs";
const verifyUnit=(G,E,Z,branch)=>{let N=G.length,adj=Array.from({length:4*N},()=>new Set),D=[],lookup=new Map,K=[];let pair=(i,j)=>Math.min(i,j)+"/"+Math.max(i,j),corner=(i,j)=>4*i+G[i].indexOf(j),bind=(x,y)=>{adj[x].add(y);adj[y].add(x);};for(let[i,g]of G.entries()){if(g.length!==4||new Set(g).size!==4||g.includes(i)||g.some(j=>!G[j]?.includes(i)))throw "invalid graph";for(let j=0;j<4;j++)for(let k=j+1;k<4;k++)D.push([4*i+j,4*i+k]);}
for(let {A,B}of E){let i=Math.floor(A[0]/4),j=Math.floor(B[0]/4);let x=corner(i,j),y=corner(j,i);if(i>=j||!G[i].includes(j)||new Set(A).size!==3||new Set(B).size!==3||A.some(a=>Math.floor(a/4)!==i||a===x)||B.some(b=>Math.floor(b/4)!==j||b===y))throw "invalid edge";let k=pair(i,j);if(lookup.has(k))throw "duplicate edge";lookup.set(k,{A,B,P:[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]});for(let q=0;q<4;q++)D.push([x,4*j+q],[4*i+q,y]);}if(lookup.size!==2*N)throw "incomplete";
let C=0;for(let s=0;s<N;s++)(function rec(P){let t=P.at(-1);for(let v of G[t]){if(v===s&&P.length>=3&&P[1]<t){let n=P.length;for(let i=0;i<n;i++)for(let j=i+2;j<n;j++)if(!(i===0&&j===n-1)&&G[P[i]].includes(P[j]))return;C++;for(let i=0;i<n;i++){let a=P[i],b=P[(i+1)%n],u=corner(a,P[(i+n-1)%n]),v=corner(b,P[(i+2)%n]);if(a>b){[a,b]=[b,a];[u,v]=[v,u];}let e=lookup.get(pair(a,b));e.P=e.P.filter(f=>e.B[f[e.A.indexOf(u)]]===v);}}else if(v>s&&P.length<5&&!P.includes(v))rec([...P,v]);}})([s]);
let R=[];function common(e){if(e.P.length===0)throw "no candidates";e.A.forEach((a,i)=>{if(e.P.every(f=>f[i]===e.P[0][i]))bind(a,e.B[e.P[0][i]]);});}for(let r of lookup.values()){common(r);if(r.P.length>1)R.push(r);}
for(let {q,p,z} of Z.unit){let r=R[q],id=r?.P.findIndex(f=>f.join()===p.join())??-1;if(id<0||!D[z])throw "bad reject";let [x,y]=D[z],extra=new Map();for(let i=0;i<3;i++){let a=r.A[i],b=r.B[p[i]];if(!extra.has(a))extra.set(a,[]);if(!extra.has(b))extra.set(b,[]);extra.get(a).push(b);extra.get(b).push(a);}let path=[x],seen=new Set(path);for(let t of path){if(seen.has(y))break;for(let u of [...adj[t],...extra.get(t)??[]])if(!seen.has(u)){seen.add(u);path.push(u);}}if(!seen.has(y))throw "no conflict";r.P.splice(id,1);common(r);}
let groups=new Int32Array(4*N).fill(-1);for(let s=0;s<groups.length;s++)if(groups[s]<0){groups[s]=s;let q=[s];for(let t of q)for(let u of adj[t])if(groups[u]<0){groups[u]=s;q.push(u);}}
let result={cycles:C,records:Z.unit.length,classes:new Set(groups).size,residual:R.filter(r=>r.P.length>1).length};if(branch){let u=x=>{while(branch.base[x]!==x)x=branch.base[x];return x;};let M=new Map;for(let i=0;i<groups.length;i++){if(M.has(groups[i])&&M.get(groups[i])!==u(i))throw "base differs";M.set(groups[i],u(i));}if(new Set(M.values()).size!==M.size)throw "base coarser";let DK=new Set(D.map(([x,y])=>[u(x),u(y)].sort((a,b)=>a-b).join()));for(let {Q} of branch.cert)for(let d of Q)if(!DK.has([...d].sort((a,b)=>a-b).join()))throw "unknown forbidden pair";let live=new Map(R.filter(r=>r.P.length>1).map(r=>[r.A.join(),r])),covered=new Set;for(let {c}of branch.cert)for(let r of c){let a=r.A.join(),x=live.get(a);if(!x||x.B.join()!==r.B.join()||JSON.stringify(x.P)!==JSON.stringify(r.P)||covered.has(a))throw "residual differs";covered.add(a);}if(covered.size!==live.size)throw "missing residual";result.branchInputChecked=true;}return result;};

const input=process.argv[2];
if(!input)throw Error("Usage: node verify-partners.mjs certificate.json [published-facets.dat]");
const {graph:h,unit,branch:b}=JSON.parse(fs.readFileSync(input,"utf8"));
const initial=verifyUnit(h.G,h.E,{unit},b);
const ref=b.base.slice();
function root(P,x){let ttl=P.length;while(P[x]!==x){if(!ttl--)throw Error("Invalid parent cycle");x=P[x];}return x;}
for(let {A,B}of h.E)for(let i=0;i<3;i++)ref[root(ref,A[i])]=root(ref,B[i]);
const refFacets=h.G.map((_,i)=>[0,1,2,3].map(j=>root(ref,4*i+j))),ridge=new Map;
for(let [i,t]of refFacets.entries()){if(new Set(t).size!==4)throw Error("Invalid reference facet");for(let j=0;j<4;j++){let k=t.filter((_,i)=>i!==j).sort((a,b)=>a-b).join();(ridge.get(k)??ridge.set(k,[]).get(k)).push(i);}}
for(let v of ridge.values())if(v.length!==2||!h.G[v[0]].includes(v[1]))throw Error("Reference ridge mismatch");
if(process.argv[3]){const P=fs.readFileSync(process.argv[3],"utf8").split("\n").filter(l=>/^\s*\d+\s+\d+\s+\d+\s+\d+\s*$/.test(l)).map(l=>l.trim().split(/\s+/).map(Number));if(P.length!==refFacets.length)throw Error("Source facet count");const M=new Map,N=new Map;for(let [i,t]of refFacets.entries())for(let j=0;j<4;j++){let a=t[j],b=P[i][j];if(M.has(a)&&M.get(a)!==b||N.has(b)&&N.get(b)!==a)throw Error("Published facets do not match");M.set(a,b);N.set(b,a);}}
const U=b.base.slice(),D=b.cert.flatMap(({Q})=>Q);
let R=b.cert.flatMap(x=>x.c).map(o=>({...o,V:o.A.map(x=>root(ref,x))})),H;
function join(r){for(let j=0;j<3;j++)U[root(U,r.A[j])]=root(U,r.B[r.P[0][j]]);}
const passes=[];
for(;;){let K=new Set(D.map(([a,b])=>[root(U,a),root(U,b)].sort((a,b)=>a-b).join()));H=new Map;for(let {V,P}of R)for(let p of P)for(let i=0;i<3;i++)if(i!==p[i]){for(let[x,y]of [[V[i],V[p[i]]],[V[p[i]],V[i]]])(H.get(x)??H.set(x,new Set).get(x)).add(y);}
let trim=0,rr=[];for(let r of R){let {V,A,B,P}=r;let Q=P.filter(p=>{if(!p.every((x,i)=>x===i)&&(!V.every(x=>H.has(x))||!p.every((x,i)=>x===i||H.get(V[x])?.size>=2&&H.get(V[i])?.size>=2)))return false;let L=new Map,S=new Set;function f(x){while(L.has(x))x=L.get(x);return x;}for(let j=0;j<3;j++){let a=root(U,A[j]),b=root(U,B[p[j]]);S.add(a);S.add(b);a=f(a);b=f(b);if(a!==b)L.set(a,b);}let t=[...S].sort((a,b)=>a-b);return t.every((a,i)=>t.slice(i+1).every(b=>f(a)!==f(b)||!K.has(a+","+b)));});if(!Q.length)throw "No reference option survived";trim+=P.length-Q.length;if(Q.length>1)rr.push({...r,P:Q});else join({...r,P:Q});}
passes.push({before:R.length,after:rr.length});R=rr;if(!trim)break;
}
const degrees={};for(let S of H.values())degrees[S.size]=(degrees[S.size]??0)+1;
const maximum=Math.max(0,...[...H.values()].map(S=>S.size));
if(maximum>2)throw Error("Degree-two theorem does not close this instance");
console.log(JSON.stringify({initial,passes,remainingFacesBeforeTheorem:R.length,partnerDegrees:degrees,facets:refFacets.length,vertices:new Set(refFacets.flat()).size,referenceCompared:!!process.argv[3]}));
