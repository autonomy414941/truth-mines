/* An integer-only check for the M2 directional wave. No external packages. */
const S=10n**43n;
function fl(a,b){if(b<0n)return fl(-a,-b);const q=a/b;return a<0n && a%b!==0n?q-1n:q;}
const ce=(a,b)=>-fl(-a,b), ix=(n,d=1n)=>[fl(n*S,d),ce(n*S,d)];
const mn=a=>a.reduce((x,y)=>x<y?x:y), mx=a=>a.reduce((x,y)=>x>y?x:y);
const ad=(a,b)=>[a[0]+b[0],a[1]+b[1]], ng=a=>[-a[1],-a[0]], sb=(a,b)=>ad(a,ng(b));
const sc=(a,k)=>k<0n?ng(sc(a,-k)):[a[0]*k,a[1]*k];
const mu=(a,b)=>{const q=a.flatMap(x=>b.map(y=>x*y));return [fl(mn(q),S),ce(mx(q),S)];};
function di(a,b){
  if(b[0]<=0n&&b[1]>=0n)throw Error("division interval contains zero");
  const lo=[],hi=[];
  for(const x of a)for(const y of b){lo.push(fl(x*S,y));hi.push(ce(x*S,y));}
  return [mn(lo),mx(hi)];
}
const mini=(a,b)=>[mn([a[0],b[0]]),mn([a[1],b[1]])], maxi=(a,b)=>ng(mini(ng(a),ng(b)));
const zero=ix(0n),one=ix(1n),two=ix(2n);
function requireThis(x,msg){if(!x)throw Error(msg);}
function isqrt(n){
  requireThis(n>=0n,"square root argument");
  let l=0n,h=1n;
  while(h*h<=n)h*=2n;
  while(h-l>1n){const m=(l+h)>>1n;if(m*m<=n)l=m;else h=m;}
  return l;
}
// Isolate 2 cos(pi/21) in the degree-six trace polynomial.
// The elementary bounds 333/106 < pi < 355/113 and the first few
// alternating cosine terms put 2 cos(pi/21) between 1.977 and 1.979.
const pc=[1n,8n,8n,-6n,-6n,1n,1n];
const trace=(z)=>pc.reduce((v,c,i)=>v+c*z**BigInt(i)*S**BigInt(6-i),0n);
let zl=1977n*S/1000n, zh=1979n*S/1000n;
const minAngle=ix(333n,2226n),maxAngle=ix(355n,2373n);
const cosLower=sb(one,di(mu(maxAngle,maxAngle),two));
const amin2=mu(minAngle,minAngle);
const cosUpper=ad(sb(one,di(amin2,two)),di(mu(amin2,amin2),ix(24n)));
requireThis(sc(cosLower,2n)[0]>zl&&sc(cosUpper,2n)[1]<zh,"analytic cosine bracket");
requireThis(trace(zl)<0n&&trace(zh)>0n,"trace bracket");
const dmin=pc.slice(1).reduce((v,c,j)=>v+c*BigInt(j+1)*(c>=0n?zl:zh)**BigInt(j)*S**BigInt(5-j),0n);
requireThis(dmin>0n,"trace monotonicity");
while(zh-zl>1n){
  const m=(zl+zh)>>1n;
  if(trace(m)>0n)zh=m;else zl=m;
}
const cos=di([zl,zh],two),u=sb(one,mu(cos,cos));
const sin=[isqrt(u[0]*S),isqrt(u[1]*S)+1n];
const zm=(a,b)=>[sb(mu(a[0],b[0]),mu(a[1],b[1])),ad(mu(a[0],b[1]),mu(a[1],b[0]))];
const roots=[[one,zero]];
for(let i=1;i<42;i++)roots.push(zm(roots[i-1],[cos,sin]));
// Independent computation of delta from its cyclotomic numerator.
// 7/(zeta^a-zeta^(-a)) = zeta^a sum_{j=1}^6 j zeta^(2aj).
const poly=[1,1,0,-1,-1,0,1,0,-1,-1,0,1,1];
const unit=[1,0,0,0,0,0,0,0,0,0,0,0],x=[0,1,0,0,0,0,0,0,0,0,0,0];
function pm(a,b){
  const c=Array(23).fill(0);
  for(let i=0;i<12;i++)for(let j=0;j<12;j++)c[i+j]+=a[i]*b[j];
  for(let i=22;i>=12;i--)for(let j=0;j<12;j++)c[i-12+j]-=c[i]*poly[j];
  return c.slice(0,12);
}
const powers=[unit];
for(let i=1;i<42;i++)powers.push(pm(powers.at(-1),x));
function recip7(a){
  const p=Array(12).fill(0);
  for(let j=1;j<=6;j++){
    const k=(6*a*(2*j+1)%42+42)%42;
    for(let i=0;i<12;i++)p[i]+=j*powers[k][i];
  }
  return p;
}
const dn=pm(powers[14],recip7(1)).map((v,i)=>v-recip7(4)[i]);
const cn=pm(powers[28],recip7(-1)).map((v,i)=>v-recip7(-4)[i]);
requireThis(pm(dn,cn).join()===[49,...Array(11).fill(0)].join(),"delta norm");
const delta=[0,1].map(k=>di(dn.reduce((t,x,i)=>ad(t,sc(roots[i][k],BigInt(x))),zero),ix(7n)));
const inv=[delta[0],ng(delta[1])];
const q=n=>ix(n,10n**12n),H=q(514531959937n),beta=q(260815081976n),gamma=q(772615375138n);
const shear=q(288190399n),width=q(1839010000000n),tau=q(1046284184031n),tt=mu(tau,tau),den=ad(one,tt);
const rot=[di(sb(one,tt),den),di(sc(tau,2n),den)],period=sc(H,3n),facts=[];
function addBounds(a,b,isUpper,expr,value,dir){
  for(let i=-2n;i<=2n;i++){
    const left=maxi(zero,ad(a,sc(H,i))),right=mini(H,ad(b,sc(H,i)));
    if(left[0]<right[1])facts.push({left,right,isUpper,expr,value,dir});
  }
}
function checkDirection(uv,id){
  let v=uv[1],u=ad(uv[0],mu(shear,v));
  if(u[1]<0n){u=ng(u);v=ng(v);}
  requireThis(u[0]>0n&&u[1]<width[0],"nonpositive or too wide direction");
  for(let c=0;c<2;c++){
    const w=c?sb(v,gamma):v;
    for(let j=-1n;j<=1n;j++){
      const t=sb(w,sc(period,j));
      if(t[0]>=H[1]||t[1]<=-H[1])continue;
      const a=maxi(zero,ng(t)),b=mini(H,sb(H,t)),pu=sb(width,u);
      if(c){
        addBounds(a,b,true,"p-u",pu,id);
        addBounds(sb(ad(a,t),beta),sb(ad(b,t),beta),false,"u",u,id);
      }else{
        addBounds(ad(a,t),ad(b,t),true,"u",u,id);
        addBounds(sb(a,beta),sb(b,beta),false,"p-u",pu,id);
      }
    }
  }
}
let num=0;
for(let j=-2;j<=2;j++){
  let w=[one,zero];
  for(let i=0;i<Math.abs(j);i++)w=zm(w,j<0?inv:delta);
  for(let k=0;k<21;k++)checkDirection(zm(rot,zm(w,roots[k])),num++);
}
facts.push({left:zero,right:H,isUpper:false,expr:"floor",value:q(750000000000n),dir:-1});
facts.push({left:zero,right:H,isUpper:true,expr:"ceiling",value:sb(width,q(750000000000n)),dir:-1});
let pairs=0,equality=0,gap=null;
for(const a of facts.filter(t=>!t.isUpper))for(const b of facts.filter(t=>t.isUpper)){
  if(a.right[1]<=b.left[0]||b.right[1]<=a.left[0])continue;
  pairs++;
  if(a.dir===b.dir&&a.expr===b.expr){equality++;continue;}
  const g=b.value[0]-a.value[1];
  requireThis(g>0n,"unresolved or incompatible overlapping bounds: "+a.dir+", "+b.dir);
  if(gap===null||g<gap)gap=g;
}
requireThis(num===105&&facts.length===370&&pairs===22905&&equality===18,"structure counts");
console.log("105 direction representatives; 370 interval bounds; 22905 possible overlaps");
console.log("18 exact equalities; other gaps exceed 0.00002605984719");
requireThis(gap>ix(2605984719n,100000000000000n)[1],"strict gap");
