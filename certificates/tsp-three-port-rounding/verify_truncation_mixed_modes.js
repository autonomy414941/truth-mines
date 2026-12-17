"use strict";
function check(b,m){if(!b)throw Error(m);}
function* perms(a){if(!a.length){yield [];return;}for(let i=0;i<a.length;i++)for(const p of perms(a.filter((_,j)=>i!==j)))yield[a[i],...p];}
const V=[3,12,17,6,24,20,18,10,9,5], Q=V.map(a=>V.flatMap((b,i)=>a&b?[]:[i]));
const P=(a,b)=>10*a+b, cls=e=>Math.floor(e[0]/10)===Math.floor(e[1]/10)?0:1;
const ports=Q.flatMap((ns,i)=>ns.map(j=>P(i,j)));
const E=ports.flatMap(id=>{
 const i=Math.floor(id/10),j=id%10;
 return [[id,P(j,i)],...Q[i].filter(k=>k!==j).map(k=>[id,P(i,k)])];
});
const keys=E.map(e=>e.join(","));
let c=[1,2,3,4,9,7,5,8,6],lift=[], ec=[];
for(let k=0;k<9;k++){
 const u=c[k],v=c[(k+1)%9],w=c[(k+8)%9],j=Q[u].find(x=>x!==v&&x!==w);
 lift.push([P(u,w),P(u,j)],[P(u,j),P(u,v)],[P(u,v),P(v,u)]);
}
const attach=[[P(1,0),P(0,1)],...Q[0].filter(v=>v!==1).map(v=>[P(0,1),P(0,v)])];
for(let i=0;i<10;i++)for(let j of Q[i].slice(1))ec.push([P(i,Q[i][0]),P(i,j)]);
for(let i=0;i<8;i++)ec.push([P(c[i],c[i+1]),P(c[i+1],c[i])]);
ec.push([P(1,0),P(0,1)]);
check(new Set(lift.map(e=>e[0])).size===27&&lift.every((e,i)=>e[1]===lift[(i+1)%27][0]),"bad lifted cycle");
function tree(es,contract){
 const M=new Map(ports.map(i=>[i,i]));
 const f=i=>M.get(i)===i?i:f(M.get(i));
 if(contract)for(const [u,v] of lift)M.set(f(u),f(v));
 for(const [u,v] of es){check(f(u)!==f(v),"tree cycle");M.set(f(u),f(v));}
 check(ports.every(x=>f(x)===f(ports[0])),"tree disconnected");
}
tree(attach,true);tree(ec,false);
const totals=[new Map(),new Map(),new Map()];
for(const p of perms([0,1,2,3,4]))for(const rev of [false,true]){
 const f=V.map(m=>V.indexOf(p.reduce((n,b,i)=>n|((m>>i&1)<<b),0)));
 function image(id){return P(f[Math.floor(id/10)],f[id%10]);}
 [lift,attach,ec].forEach((es,k)=>{for(let [a,b] of es){
  let e=(rev?[image(b),image(a)]:[image(a),image(b)]).join(",");
  check(keys.includes(e),"wrong symmetry image");totals[k].set(e,1+(totals[k].get(e)||0));
 }});
}
for(const e of E){
 const a=totals.map(m=>m.get(e.join(",")));
 const p=process.argv.includes("--negative")?21:20;
 check(9*p*a[0]===2*27*240,"directed cycle marginal is not 2/9");
 check(9*(p*a[0]+2*p*a[1]+2*(27-p)*a[2])<=4*27*240,"thin coordinate budget");
 check(a[0]===72&&a[1]===8&&a[2]===(cls(e)===0?80:72),"wrong orbit totals");
}
console.log("PASS truncated Petersen mixed local modes");
