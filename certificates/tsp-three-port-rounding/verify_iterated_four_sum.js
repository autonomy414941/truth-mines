"use strict";
function check(ok,msg){if(!ok)throw Error(msg);}
const G={"n":16,"E":[[0,2],[0,3],[1,2],[1,3],[4,6],[1,6],[2,5],[3,4],[7,8],[7,9],[4,9],[5,8],[6,7],[10,14],[10,15],[11,13],[11,14],[11,15],[12,13],[12,14],[5,13],[0,15],[8,12],[9,10]],"c":[0,0,1,1,0,0,1,0,1,1,0,0,0,1,1,1]}, W=[1,0,0,1,1,0,0,0,1,1,0,1,0,0,1,0,1,0,1,0,0,1,0,0], decomposition=[[0,3,4,8,17,19,20,23],[1,2,10,11,12,14,16,18],[5,6,7,9,13,15,21,22]], chain=[{"H":8,"delG":[2,4],"delH":[3,4],"seam":[[0,7],[1,8],[2,6],[3,5]],"coin":[0,1]},{"H":6,"delG":[4,9],"delH":[0,4],"seam":[[4,11],[5,10],[6,8],[7,9]],"coin":[1,0]},{"H":8,"delG":[6,8],"delH":[2,5],"seam":[[5,13],[0,15],[8,12],[9,10]],"coin":[0,1]}];
const K={n:6,c:[0,0,0,1,1,1],E:[[0,3],[0,4],[0,5],[1,3],[1,4],[1,5],[2,3],[2,4],[2,5]]};
const C={n:8,c:[0,0,0,0,1,1,1,1],E:Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>j!==i?[i,4+j]:null).filter(Boolean)).flat()};
function glue(X,Y,st){const [a,b]=st.delG,[c,d]=st.delH,V=[],cols=[];
for(let u=0;u<X.n;u++)if(u!==a&&u!==b){V[u]=cols.length;cols.push(X.c[u]);}
for(let u=0;u<Y.n;u++)if(u!==c&&u!==d){V[X.n+u]=cols.length;cols.push(Y.c[u]);}
const E=X.E.filter(([u,v])=>u!==a&&u!==b&&v!==a&&v!==b).map(([u,v])=>[V[u],V[v]]);
E.push(...Y.E.filter(([u,v])=>u!==c&&u!==d&&v!==c&&v!==d).map(([u,v])=>[V[X.n+u],V[X.n+v]]));
function terminals(G,a,b,offset){return G.E.flatMap(([u,v])=>u===a||u===b?(v===a||v===b?[]:[V[offset+v]]):v===a||v===b?[V[offset+u]]:[]).sort((x,y)=>x-y).join();}
const L=(t)=>st.seam.map(e=>e[t]).sort((x,y)=>x-y).join();
check(L(0)===terminals(X,a,b,0)&&L(1)===terminals(Y,c,d,X.n),"bad four-sum wiring");
E.push(...st.seam);return {n:cols.length,c:cols,E};}
const replay=chain.reduce((g,s)=>glue(g,s.H===6?K:C,s),K);
check(JSON.stringify(replay)===JSON.stringify({n:G.n,c:G.c,E:G.E}),"four-sum reconstruction");
const cuts=[];for(let s=1;s<(1<<(G.n-1));s++){
 const F=G.E.flatMap(([u,v],i)=>(s>>u&1)!==(s>>v&1)?[i]:[]);
 check(F.length>=3,"not 3-edge-connected");
 if(F.length===4)cuts.push(F);
}
const Adj=Array.from({length:G.n},()=>[]);
G.E.forEach(([u,v],j)=>{check(G.c[u]!==G.c[v],"not bipartite");Adj[u].push([v,j]);Adj[v].push([u,j]);});
check(Adj.every(x=>x.length===3),"not cubic");
const L=G.c.flatMap((c,i)=>c?[]:[i]);let total=0,good=0,bound=Infinity;
function enumM(i,used,es){if(i===L.length){total++;if(!cuts.some(s=>s.every(j=>es.includes(j)))){good++;bound=Math.min(bound,es.reduce((a,j)=>a+W[j],0));}return;}
 for(const [v,j] of Adj[L[i]])if(!(used>>v&1))enumM(i+1,used|1<<v,[...es,j]);
}
if(process.argv.includes("--negative"))W.fill(0);
enumM(0,0,[]);
check(total===41&&good===20&&cuts.length===35,"matching census differs");
check(3*bound>W.reduce((a,x)=>a+x,0),"no separation of uniform cover");
for(let j=0;j<G.E.length;j++)check(decomposition.filter(M=>M.includes(j)).length===1,"not a matching decomposition");
for(const M of decomposition){const d=Array(G.n).fill(0),seen=new Set();let k=0;for(const j of M){const [u,v]=G.E[j];d[u]++;d[v]++;}
 check(d.every(x=>x===1),"invalid matching");
 for(let u=0;u<G.n;u++)if(!seen.has(u)){k++;const Q=[u];seen.add(u);for(const v of Q)for(const [w,j] of Adj[v])if(!M.includes(j)&&!seen.has(w)){seen.add(w);Q.push(w);}}
 check(k<=3,"tree packing condition not warranted");
}
console.log("PASS iterated four-sum separation and ordinary cover repair");
const fs=require("node:fs"), path=require("node:path");
const D=JSON.parse(fs.readFileSync(path.join(__dirname,"four-sum-k33-counter.json"),"utf8"));
const GG=D.G,g=GG.steps.reduce((g,s)=>glue(g,K,s),K);
check(JSON.stringify(g)===JSON.stringify({n:GG.n,c:GG.c,E:GG.E}),"K33 construction");
const dd=[];for(let k=1;k<(1<<(GG.n-1));k++){
 const C=GG.E.flatMap(([u,v],i)=>(k>>u&1)!==(k>>v&1)?[i]:[]);
 check(C.length>=3,"K33 chain not 3-edge-connected");if(C.length===4)dd.push(C);
}
const aa=Array.from({length:GG.n},()=>[]);GG.E.forEach(([u,v],j)=>{check(GG.c[u]!==GG.c[v],"K33 chain not bipartite");aa[u].push([v,j]);aa[v].push([u,j]);});
check(aa.every(N=>N.length===3),"K33 chain not cubic");
const U2=GG.c.flatMap((c,i)=>c?[]:[i]);let all2=0,good2=0,min2=Infinity;
function enum2(i,used,es){if(i===U2.length){all2++;if(!dd.some(s=>s.every(j=>es.includes(j)))){good2++;min2=Math.min(min2,es.reduce((a,j)=>a+D.W[j],0));}return;}
 for(const [v,j] of aa[U2[i]])if(!(used>>v&1))enum2(i+1,used|1<<v,[...es,j]);
}
enum2(0,0,[]);
check(all2===27&&good2===16&&dd.length===29,"K33 chain census differs");
check(3*min2>D.W.reduce((a,x)=>a+x,0),"no separation in K33 chain");
console.log("PASS K33-only four-sum obstruction");
