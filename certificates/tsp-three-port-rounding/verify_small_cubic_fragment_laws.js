"use strict";
const fs=require("node:fs"), path=require("node:path");
function check(x,m){if(!x)throw Error(m);}
const manifest=JSON.parse(fs.readFileSync(path.join(__dirname,"small-cubic-fragment-laws.json"),"utf8"));
const V0=[[2,2,2],[2,2,4],[2,6,8],[2,8,8],[4,4,8],[5,5,8],[6,6,6]];
const ord=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const V=new Set(V0.flatMap(v=>ord.map(p=>p.map(i=>v[i]).join(","))));
check(V.size===20,"profile count differs");
function bits(E,n){const A=Array(n).fill(0);for(const [u,v] of E){check(u!==v&&u>=0&&v>=0&&u<n&&v<n&&!(A[u]>>v&1),"invalid simple graph");A[u]|=1<<v;A[v]|=1<<u;}return A;}
function rootedEq(A,B){let P=[0],used=1;
 function rec(i){if(i===A.length)return true;for(let v=1;v<A.length;v++)if(!(used>>v&1)){
  if(P.some((w,j)=>(A[i]>>j&1)!==(B[v]>>w&1)))continue;
  P.push(v);used|=1<<v;if(rec(i+1))return true;used^=1<<v;P.pop();
 }return false}
 return rec(1);
}
function connectedAfterTwo(E,n){
 for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++){
  const Q=[0],S=new Set(Q);for(const u of Q)for(let k=0;k<E.length;k++)if(k!==i&&k!==j){
   const [a,b]=E[k], v=a===u?b:b===u?a:-1;if(v>=0&&!S.has(v)){S.add(v);Q.push(v);}
  }if(Q.length!==n)return false;
 }return true;
}
function classCheck(n,expectedRaw,expectedGood,expectedReps){
 const bins=manifest.filter(h=>h.n===n-1), A=bins.map(h=>bits(h.E,n)), marks=new Set();
 check(A.length===expectedReps&&A.every((a,j)=>A.slice(0,j).every(b=>!rootedEq(a,b))),"duplicate rooted class");
 const E=[[0,1],[0,2],[0,3]], d=Array(n).fill(0);d[0]=3;d[1]=d[2]=d[3]=1;
 let raw=0,good=0;
 function gen(i){if(i===n){check(d.every(x=>x===3),"wrong generated degree");raw++;if(!connectedAfterTwo(E,n))return;good++;let x=bits(E,n);const hit=A.findIndex(y=>rootedEq(x,y));check(hit>=0,"missing rooted cubic graph");marks.add(hit);return;}
 function choose(j,k){if(!k){gen(i+1);return;}
  for(let v=j;v<=n-k;v++)if(d[v]<3){d[i]++;d[v]++;E.push([i,v]);choose(v+1,k-1);E.pop();d[i]--;d[v]--;}
 }choose(i+1,3-d[i]);}
 gen(1);check(raw===expectedRaw&&good===expectedGood&&marks.size===expectedReps,"rooted census mismatch");
}
classCheck(4,1,1,1);classCheck(6,7,7,2);classCheck(8,553,480,8);

if(process.argv.includes("--negative")){
 const tgt=manifest[0].out[0].R, i=tgt.findIndex((r,j)=>j>0&&r[0]!==tgt[0][0]);
 check(i>=0,"missing mutation row");tgt[i][2]++;tgt[0][2]--;
 if(!tgt[0][2])tgt.shift();
}
for(const h of manifest){
 check(JSON.stringify(h.F)===JSON.stringify(h.E.filter(([a,b])=>a&&b).map(([a,b])=>[a-1,b-1])),"fragment edge list mismatch");
 check(h.P.join(",")==="0,1,2","wrong port labels");
 const seen=new Set();
 for(const {d,v,R} of h.out){
  const key=v.join(","), sum=v.reduce((s,x)=>s+x,0), counts=Array(4).fill(0), use=Array(h.F.length).fill(0), odd=use.slice();
  check(V.has(key)&&!seen.has(key)&&d>0&&Number.isInteger(d),"invalid profile");
  seen.add(key);
  for(const [q,s,w] of R){
   check(Number.isInteger(q)&&q>=0&&q<=3&&s.length===h.F.length&&/^[012]+$/.test(s)&&Number.isInteger(w)&&w>0,"invalid fragment state");
   counts[q]+=w;const D=Array(h.n).fill(0),A=Array.from({length:h.n},()=>[]);
   h.F.forEach(([u,z],j)=>{let x=Number(s[j]);use[j]+=w*x;odd[j]+=w*(x&1);D[u]+=x;D[z]+=x;if(x){A[u].push(z);A[z].push(u);}});
   const want=q===3?[]:h.P.filter((_,i)=>i!==q);
   check(D.every((x,i)=>(x&1)===Number(want.includes(i))),"wrong internal-state parity");
   const Q=[0],S=new Set(Q);for(const u of Q)for(const z of A[u])if(!S.has(z)){S.add(z);Q.push(z);}
   check(S.size===h.n,"fragment state not connected");
  }
  for(let q=0;q<4;q++)check(18*counts[q]===d*(q===3?18-sum:sum-2*v[q]),"wrong conditioned pattern mixture");
  check(use.every(x=>9*x<=8*d)&&odd.every(x=>9*x>=2*d),"fragment budget violated");
 }
 check(seen.size===20,"incomplete boundary census");
}
console.log("PASS all small cubic rooted fragments and 220 exact profiles");
