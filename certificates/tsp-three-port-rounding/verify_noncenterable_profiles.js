"use strict";
function check(ok,msg){if(!ok)throw Error(msg);}
const n=10,E=[[0,5],[0,8],[0,7],[1,6],[1,9],[1,5],[2,7],[2,6],[2,8],[3,8],[3,5],[3,9],[4,9],[4,7],[4,6]],weights=[1,1,0,1,0,0,1,2,0,1,1,1,0];
const A=Array.from({length:n},()=>[]);E.forEach(([u,v],i)=>{check(u<5&&v>=5,"not bipartite");A[u].push([v,i]);A[v].push([u,i]);});check(A.every(y=>y.length===3),"not cubic");
for(let s=1;s<1<<(n-1);s++)check(E.filter(([u,v])=>(s>>u&1)!==(s>>v&1)).length>=3,"not 3-edge-connected");
const M=[];
function gen(i,m,z){if(i===5){M.push(z);return;}for(const [v,j] of A[i])if(!(m>>v&1))gen(i+1,m|1<<v,[...z,j]);}gen(0,0,[]);
check(M.length===13,"matching count");
const witness=[[1,0,8,[1]],[2,0,13,[1,3]],[3,4,7,[3,6]],[5,3,0,[0,1]],[7,6,3,[0,4]],[9,10,1,[4,5,6]]];
for(const [e,a,b,Y] of witness){
 const [u,v]=E[e];
 check(a!==e&&b!==e&&A[u].some(t=>t[1]===a)&&A[v].some(t=>t[1]===b),"not a profile equation");
 const X=M.flatMap((p,j)=>p.includes(a)&&p.includes(b)?[j]:[]);
 check(X.join()===Y.join(),"incorrect forced support");
}
const known=new Map();let bad=false;
for(const [e,a,b,Y] of witness){
 const residual=1-Y.reduce((s,j)=>s+(known.get(j)||0),0);
 const rest=Y.filter(j=>!known.has(j));if(residual<0){bad=true;break;}
 if(rest.length===1)known.set(rest[0],residual);
}
check(bad,"expected contradiction of nonnegative centered weights");
if(process.argv.includes("--negative"))weights[0]--;
check(weights.reduce((s,x)=>s+x,0)===9,"bad denominator-nine witness");
for(let e=0;e<E.length;e++){
 check(M.reduce((s,p,i)=>s+(p.includes(e)?weights[i]:0),0)===3,"wrong marginal");
 let [u,v]=E[e];for(let [,a] of A[u])if(a!==e)for(let [,b] of A[v])if(b!==e){
  check(M.reduce((s,p,i)=>s+(p.includes(a)&&p.includes(b)?weights[i]:0),0)>=1,"ineligible port cell");
 }
}
console.log("PASS noncenterable graph with eligible matching law");
