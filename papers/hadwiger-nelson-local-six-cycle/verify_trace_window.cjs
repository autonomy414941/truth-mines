'use strict';
// Exact certificate for the mixed-threshold window in README.md.
// Each coordinate row gives integer coefficients in 1,sqrt(3),sqrt(11),sqrt(33), divided by 12.
const points=[[[0,0,0,0],[0,0,0,0]],[[6,0,0,0],[0,-6,0,0]],[[0,0,0,4],[0,-4,0,0]],[[3,0,0,1],[0,-1,3,0]],[[3,0,0,-1],[0,-1,-3,0]],[[3,0,0,1],[0,1,-3,0]],[[-7,0,0,1],[0,-1,1,0]],[[2,0,0,0],[0,4,-2,0]],[[5,0,0,-1],[0,1,1,0]],[[-1,0,0,1],[0,-3,1,0]],[[-4,0,0,0],[0,2,-2,0]],[[-4,0,0,0],[0,6,-2,0]],[[11,0,0,-1],[0,-1,1,0]],[[-3,0,0,1],[0,3,-3,0]],[[3,0,0,-1],[0,3,-3,0]],[[-6,0,0,0],[0,2,0,0]],[[0,0,0,0],[0,4,0,0]],[[-1,0,0,1],[0,1,1,0]],[[6,0,0,0],[0,2,0,0]],[[6,0,0,0],[0,-2,0,0]],[[2,0,0,0],[0,8,-2,0]],[[6,0,0,-2],[0,4,0,0]],[[-6,0,0,2],[0,4,0,0]],[[8,0,0,0],[0,6,-2,0]],[[6,0,0,-2],[0,-4,0,0]],[[-4,0,0,2],[0,0,-2,0]],[[5,0,0,1],[0,-1,1,0]],[[5,0,0,-1],[0,5,1,0]],[[-10,0,0,0],[0,0,-2,0]],[[-1,0,0,1],[0,5,1,0]],[[5,0,0,1],[0,3,1,0]],[[0,0,0,2],[0,-6,0,0]],[[3,0,0,3],[0,-3,3,0]]];
function verify(pts,tb){

const S=10n**27n;
const floor=(n,d)=>n>=0n?n/d:-((-n+d-1n)/d), ceil=(n,d)=>-floor(-n,d);
const frac=(n,d=1)=>{n=BigInt(n)*S;d=BigInt(d);return [floor(n,d),ceil(n,d)];};
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]], neg=x=>[-x[1],-x[0]], sub=(x,y)=>add(x,neg(y));
const mul=(x,y)=>{let a=x.flatMap(p=>y.map(q=>p*q)).sort((p,q)=>p<q?-1:p>q?1:0);return [floor(a[0],S),ceil(a[3],S)];};
const inv=x=>{if(x[0]<=0n)throw 'division';return [floor(S*S,x[1]),ceil(S*S,x[0])];};const div=(x,y)=>mul(x,inv(y));
const isqrt=n=>{let a=0n,b=n+1n;while(b-a>1n){const m=(a+b)>>1n;if(m*m<=n)a=m;else b=m;}return a;};
const sqr=x=>mul(x,x);
const sqrt=x=>{if(x[0]<0n)throw 'sqrt';return [isqrt(x[0]*S),isqrt(x[1]*S)+1n];};
const Z=frac(0),O=frac(1),H=frac(1,2),A=sqrt(frac(3)),B=sqrt(frac(11)),C=sqrt(frac(33));
const ev=p=>div([O,A,B,C].map((q,i)=>mul(q,frac(p[i]))).reduce(add,Z),frac(12));
const cm=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))];
const ca=(a,b)=>a.map((x,i)=>add(x,b[i])),cr=(x,y)=>sub(mul(x[0],y[1]),mul(x[1],y[0]));
const rot=t=>{let d=add(O,sqr(t));return [div(sub(O,sqr(t)),d),div(mul(frac(2),t),d)];};
const rr=rot(frac(59373,1000000)), sh=[frac(-260342,1000000),frac(-347892,1000000)];
const tt=[frac(tb[0],1000000)[0],frac(tb[1],1000000)[1]],u=rot(tt);
let roots=[[O,Z]];for(let i=1;i<6;i++)roots.push(cm(roots.at(-1),[H,mul(H,A)]));
const masks=pts.map(pair=>{
 const x=ca(cm(pair.map(ev),rr),sh), n=add(sqr(x[0]),sqr(x[1])),d=sqrt(sub(inv(n),frac(1,4)));
 let out=63;
 for (let s of [d,neg(d)]) {
 const y=ca(x.map(q=>mul(q,H)),[neg(mul(x[1],s)),mul(x[0],s)]);
 let j=roots.findIndex((q,k)=>cr(q,y)[0]>0n&&cr(roots[(k+1)%6],y)[1]<0n);
 if(j<0)throw 'sector';const f=cr(cm(roots[j],u),y);let b=f[1]<0n?true:f[0]>0n?false:null;
 if(b===null)throw 'phase';out &= ~((1<<((j+(b?1:2))%6))|(1<<((j+(b?5:4))%6)));
 }return out;
});
const fq=[1,3,11,33];function fs(x){let q=[0,0,0,0];for(let i=0;i<4;i++)for(let j=0;j<4;j++)q[i^j]+=fq[i&j]*x[i]*x[j];return q;}
const E=[];for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++){
 const n=pts[i].map((p,k)=>fs(p.map((v,l)=>v-pts[j][k][l])));if(n[0].every((a,k)=>a+n[1][k]===(k===0?144:0)))E.push([j,i]);
}
let nodes=0;
function sat(d){nodes++;
 let changed=true;while(changed){changed=false;for(const [a,b] of E){
 if(!d[a]||!d[b])return false;const c=d[a]&d[b];if(!c)continue;
 if((d[a]&(d[a]-1))===0){d[b]^=c;changed=true;}
 if((d[b]&(d[b]-1))===0&&(d[a]&d[b])){d[a]&=~d[b];if(!d[a])return false;changed=true;}
 }}
 let v=d.findIndex(x=>(x&(x-1))!==0);if(v<0)return true;
 for(let i=0;i<6;i++)if(d[v]&(1<<i)){let a=d.slice();a[v]=1<<i;if(sat(a))return true;}return false;
}
return {masks,E,sat:sat(masks.slice()),nodes};

}
const r=verify(points,[552000,568000]);
if (points.length!==33 || r.E.length!==56 || r.sat || r.nodes!==3) {
  throw new Error('Unexpected certificate result: '+JSON.stringify(r));
}
console.log('PASS: 33 vertices, 56 exact unit edges, 3 search nodes; entire threshold square excluded.');
