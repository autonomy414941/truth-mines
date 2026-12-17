'use strict';
// Exact anchor-branch refutations for the midpoint square in README.md.
// Coordinates are integer coefficients in 1,sqrt(3),sqrt(11),sqrt(33), divided by 144, then rotated -45 degrees.
const examples=[
{"s":0,"points":[[[0,0,0,0],[0,72,0,0]],[[-60,0,0,12],[0,12,-12,0]],[[12,0,0,12],[0,-60,-12,0]],[[-24,0,0,0],[0,-72,24,0]],[[-144,0,0,0],[0,-72,0,0]],[[-108,0,0,12],[0,-60,-36,0]],[[36,0,0,-12],[0,60,-36,0]],[[36,0,0,12],[0,84,-36,0]],[[-108,0,0,12],[0,84,-36,0]],[[-108,0,0,-12],[0,60,-36,0]],[[-72,0,0,0],[0,0,0,0]],[[72,0,0,0],[0,0,0,0]],[[-144,0,0,0],[0,72,0,0]]],"fixed":[0,0,0,0,0,0,0,0,0,0,1,8,0],"D":144},
{"s":1,"points":[[[-108,0,0,0],[0,36,0,0]],[[-48,0,0,12],[0,-24,12,0]],[[96,0,0,12],[0,-24,12,0]],[[96,0,0,-12],[0,-48,12,0]],[[36,0,0,0],[0,-108,0,0]],[[36,0,0,24],[0,-84,0,0]],[[-72,0,0,12],[0,48,-36,0]],[[-108,0,0,24],[0,60,0,0]],[[-180,0,0,24],[0,-12,0,0]],[[-144,0,0,12],[0,-24,-36,0]],[[-36,0,0,0],[0,-36,0,0]],[[36,0,0,0],[0,36,0,0]],[[-180,0,0,0],[0,-36,0,0]]],"fixed":[0,0,0,0,0,0,0,0,0,0,2,16,0],"D":144},
{"s":3,"points":[[[108,0,0,0],[0,36,0,0]],[[-12,0,0,0],[0,36,-24,0]],[[-84,0,0,0],[0,-36,-24,0]],[[-120,0,0,12],[0,-24,12,0]],[[-180,0,0,0],[0,36,0,0]],[[-144,0,0,-12],[0,24,-36,0]],[[108,0,0,-24],[0,12,0,0]],[[36,0,0,-24],[0,84,0,0]],[[72,0,0,-12],[0,96,-36,0]],[[144,0,0,-12],[0,24,-36,0]],[[-36,0,0,0],[0,36,0,0]],[[36,0,0,0],[0,-36,0,0]],[[36,0,0,0],[0,108,0,0]]],"fixed":[0,0,0,0,0,0,0,0,0,0,32,4,0],"D":144}
];
function verify(pts,data,bs) {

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
const ev=p=>div([O,A,B,C].map((q,i)=>mul(q,frac(p[i]))).reduce(add,Z),frac(data.D));
const cm=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))];
const ca=(a,b)=>a.map((x,i)=>add(x,b[i])),cr=(x,y)=>sub(mul(x[0],y[1]),mul(x[1],y[0]));
const rot=t=>{let d=add(O,sqr(t));return [div(sub(O,sqr(t)),d),div(mul(frac(2),t),d)];};
const root2 = sqrt(frac(2));
const rr=[mul(H,root2),neg(mul(H,root2))],sh=[Z,Z];
const turns=bs.map(tb=>rot([frac(tb[0],1000000)[0],frac(tb[1],1000000)[1]]));
let roots=[[O,Z]];for(let i=1;i<6;i++)roots.push(cm(roots.at(-1),[H,mul(H,A)]));
const raw=pts.map(pair=>{
 const x=ca(cm(pair.map(ev),rr),sh), n=add(sqr(x[0]),sqr(x[1])),d=sqrt(sub(inv(n),frac(1,4)));
 let out=63;
 for (let s of [d,neg(d)]) {
 const y=ca(x.map(q=>mul(q,H)),[neg(mul(x[1],s)),mul(x[0],s)]);
 let j=roots.findIndex((q,k)=>cr(q,y)[0]>0n&&cr(roots[(k+1)%6],y)[1]<0n);
 if(j<0)continue;for(let c=0;c<2;c++){
  const f=cr(cm(roots[j],turns[c]),y);
  const early=f[1]<0n,late=f[0]>0n;
  if(early||late)out &= ~(1<<((j+(c===0?(early?1:2):(early?5:4)))%6));
 }
 }return out;
});
const anchor=[[[72,0,0,0],[0,0,0,0]],[[36,0,0,0],[0,36,0,0]],[[-36,0,0,0],[0,36,0,0]],[[-72,0,0,0],[0,0,0,0]],[[-36,0,0,0],[0,-36,0,0]],[[36,0,0,0],[0,-36,0,0]]];
const masks=raw.map((m,i)=>{
 if(!data.fixed[i])return m;
 const j=anchor.findIndex(q=>q.flat().join()===pts[i].flat().join());
 if(j<0)throw 'wrong anchor';
 const label=(j+(((data.s>>(j%3))&1)?0:3))%6;
 const pair=(1<<j)|(1<<((j+3)%6));
 if(m!==pair || data.fixed[i] !== (1<<label))throw 'wrong branch';
 return data.fixed[i];
});
const fq=[1,3,11,33];function fs(x){let q=[0,0,0,0];for(let i=0;i<4;i++)for(let j=0;j<4;j++)q[i^j]+=fq[i&j]*x[i]*x[j];return q;}
const E=[];for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++){
 const n=pts[i].map((p,k)=>fs(p.map((v,l)=>v-pts[j][k][l])));if(n[0].every((a,k)=>a+n[1][k]===(k===0?data.D*data.D:0)))E.push([j,i]);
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
for(const e of examples){
  const r=verify(e.points,e,[[267000,269000],[267000,269000]]);
  if(e.points.length!==13 || r.E.length!==21 || r.nodes!==3 || r.sat){
    throw new Error('Anchor certificate did not verify: '+JSON.stringify(r));
  }
  console.log('PASS: representative '+e.s+', 13 points, 21 exact edges, 3 search nodes.');
}
