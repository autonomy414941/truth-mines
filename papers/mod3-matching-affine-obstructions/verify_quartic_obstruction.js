// Exact-degree-four obstruction for the affine mod-three lift.
const {n,E,v,relation}={"n":10,"E":[[0,1],[1,2],[2,3],[3,0],[0,4],[1,4],[2,4],[3,4],[5,6],[6,7],[7,8],[8,5],[5,9],[6,9],[7,9],[0,5],[1,6],[2,7],[3,8]],"v":[2,1,0,2,0,1,1,2,0,0,0,0,0,0,0,0,0,0,0],"relation":[[-1,[0,6,18,8,14]],[1,[0,17,7,11,13]],[-1,[3,5,17,11,13]],[1,[3,16,6,11,14]],[1,[4,1,18,8,14]],[-1,[4,16,2,11,14]],[-1,[15,1,7,13,10]],[1,[15,5,2,13,10]]],"profile":[0,0,1,0,0,0,1,1,0,0,0,0,1,1,1]};
function ok(x,m){if(!x)throw Error(m);}
function matches(n,E){let dp=new Map([[0,[[]]]]);for(let j=0;j<E.length;j++){let [a,b]=E[j],mask=(1<<a)|(1<<b),q=new Map(dp);for(const [s,L] of dp)if(!(s&mask)){let k=s|mask;q.set(k,(q.get(k)??[]).concat(L.map(r=>r.concat(j))));}dp=q;}return dp.get((1<<n)-1);}
function verify(n,E,v,R){
 const F=matches(n,E),res=r=>r.reduce((a,i)=>a+v[i],0)%3,count=[0,1,2].map(x=>F.filter(r=>res(r)===x).length);
 ok(count.join(',')==="9,6,0","missing residue and counts");
 const H=new Map();for(let i=0;i<F.length;i++)for(let j=i;j<F.length;j++)for(let k=j;k<F.length;k++){let z=F[i].concat(F[j],F[k]).sort((a,b)=>a-b).join(','),s=res(F[i])+res(F[j])+res(F[k]);ok(!H.has(z)||H.get(z)===s,"cubic relation changes lifted sum");H.set(z,s);}
 const g=E.map(()=>0);let f=0,pos=0,neg=0;
 for(const [c,r] of R){ok(r.length===n/2&&new Set(r.flatMap(i=>E[i])).size===n,"perfect matching");for(const i of r)g[i]+=c;f+=c*res(r);pos+=Math.max(0,c);neg+=Math.max(0,-c);}
 ok(pos===4&&neg===4&&f===3&&g.every(x=>x===0),"quartic obstruction");
 console.log({n,edges:E.length,count,cubicTriples:F.length*(F.length+1)*(F.length+2)/6,cubicFibers:H.size,quarticImbalance:f});
}
verify(n,E,v,relation);
const G=E.slice(),w=v.slice(),R=new Map();let N=n;
for(let i=0;i<E.length;i++)if(v[i]===2){let [a,b]=E[i],x=N++,y=N++;G[i]=[a,x];w[i]=1;let j=G.length;G.push([x,y],[y,b]);w.push(0,1);R.set(i,[j,j+1]);}
ok(w.every(x=>x<2),"binary labels");
verify(N,G,w,relation.map(([c,r])=>[c,r.concat([...R].map(([i,[j,k]])=>r.includes(i)?k:j))]));
