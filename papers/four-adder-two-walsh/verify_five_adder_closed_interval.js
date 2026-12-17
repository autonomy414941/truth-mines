const S=1n<<64n, floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ceil=(a,b)=>-floor(-a,b),p=n=>[BigInt(n)*S,BigInt(n)*S],add=([a,b],[c,d])=>[a+c,b+d],neg=([a,b])=>[-b,-a],sub=(a,b)=>add(a,neg(b));function mul([a,b],[c,d]){let x=[a*c,a*d,b*c,b*d],lo=x.reduce((a,b)=>a<b?a:b),hi=x.reduce((a,b)=>a>b?a:b);return[floor(lo,S),ceil(hi,S)]}function inv([a,b]){if(a<=0n)throw Error("nonpositive denominator");return [floor(S*S,b),ceil(S*S,a)]}const div=(a,b)=>mul(a,inv(b));function rt(d,n){let l=0n,h=(n+1n)*S,m=n*S**d;while(h-l>1n){let c=(l+h)/2n;if(c**d<=m)l=c;else h=c;}return [l,h];}
function sqrti([a,b]){if(a<0n||b>=100n*S)throw Error('sqrt range');let roots=n=>{let l=0n,h=10n*S;while(h-l>1n){let c=(l+h)/2n;if(c*c<=n*S)l=c;else h=c;}return [l,h]};return [roots(a)[0],roots(b)[1]];}
const U=1<<16, low=(n)=>[n,n], exactFrac=(a,b)=>[floor(a*S,b),ceil(a*S,b)];
const pow=(x,k)=>Array.from({length:k},()=>x).reduce(mul,p(1));
const powered=[p(5),p(10)].map(x=>{let W=[];for(let i=0;i<16;i++){x=sqrti(x);W.push(x)}return W});
function dp(i,e){let v=p(1);for(let j=0;j<16;j++)if(e&(1<<(15-j)))v=mul(v,powered[i][j]);return v;}
const max=(...v)=>v.reduce((a,b)=>a>b?a:b),min=(...v)=>v.reduce((a,b)=>a<b?a:b),mabs=([a,b])=>max(-a,b);
function cert(l,h){const bb=[S*BigInt(l)/BigInt(U),S*BigInt(h)/BigInt(U)],alpha=add(p(1),bb), q=div(alpha,bb),lambda=div(sub(q,p(2)),p(2));
const A=[dp(0,l)[0],dp(0,h)[1]],B=[dp(1,l)[0],dp(1,h)[1]],Z=add(p(2),add(mul(p(10),A),mul(p(20),B))),c=div(p(32),Z),m2=div(mul(c,sub(sub(mul(p(2),B),A),p(1))),p(16)),m4=sub(div(mul(c,sub(B,A)),p(4)),m2);if(m2[0]<=0n||m4[0]<=0n)return false;
const r2=div(m4,m2),pr=div(mul(m2,m2),m4);if(pr[0]<=0n||pr[1]>=S||r2[1]>=S)return false;
const r=sqrti(r2),ww=sqrti(pr),vv=sqrti(mul(pr,sub(p(1),pr)));
const r4=mul(r2,r2),onePlus=add(p(1),r2),real=[add(sub(p(1),mul(p(10),r2)),mul(p(5),r4)),sub(sub(p(1),mul(p(2),r2)),mul(p(3),r4)),mul(onePlus,onePlus)],imag=[mul(r,add(sub(p(5),mul(p(10),r2)),r4)),mul(r,mul(onePlus,sub(p(3),r2))),mul(r,mul(onePlus,onePlus))],weights=[inv(Z),div(mul(p(5),A),Z),div(mul(p(10),B),Z)],mean=[c,mul(c,A),mul(c,B)],V=real.map((x,i)=>div(mul(vv,sub(x,p(1))),mean[i])),W=imag.map((x,i)=>div(mul(ww,x),mean[i]));
const mom=(j,k)=>weights.reduce((s,x,i)=>add(s,mul(mul(x,p(2)),mul(pow(V[i],j),pow(W[i],k)))),p(0));
const M20=mom(2,0),M02=mom(0,2),M40=mom(4,0),M04=mom(0,4),M22=mom(2,2),M30=mom(3,0),M12=mom(1,2);
const M2=[M02,sub(M20,M02)],M4=[M04,sub(mul(p(6),M22),mul(p(2),M04)),sub(add(M40,M04),mul(p(6),M22))],M3=[mul(p(3),M12),sub(M30,mul(p(3),M12))];
const A2=[sub(inv(sub(q,p(1))),M2[0]),neg(M2[1])],B2=M4.map((x,i)=>sub(p(i===0?1:0),add(mul(sub(p(1),lambda),M2[i]||p(0)),mul(lambda,x)))),C2=M3.map(x=>mul(lambda,x));
const cv=(a,b)=>{let c=Array.from({length:a.length+b.length-1},()=>p(0));for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=add(c[i+j],mul(a[i],b[j]));return c;};
const E=cv(A2,B2),F=cv(C2,C2);for(let i=0;i<3;i++)E[i+1]=sub(E[i+1],F[i]);
const check=(f)=>{const n=f.length-1,fs=[1n,1n,2n,6n],choose=(a,b)=>fs[a]/fs[b]/fs[a-b];let P=Array.from({length:n+1},(_,j)=>f.slice(0,j+1).reduce((s,x,i)=>s+x[0]*choose(j,i)*fs[i]*fs[n-i],0n)),todo=[[P,0]];while(todo.length){let [z,k]=todo.pop();if(z.every(x=>x>0n))continue;if(z[0]<=0n||z.at(-1)<=0n||k>=8)return false;let l=[z[0]],r=[z.at(-1)];while(z.length>1){z=z.slice(0,-1).map((x,i)=>floor(x+z[i+1],2n));l.push(z[0]);r.push(z.at(-1));}todo.push([l,k+1],[r.reverse(),k+1]);}return true;};
return check(A2)&&check(B2)&&check(E);}
let todo=[[Math.floor(U/3),3*U/8,0]],n=0,d=0,fail=0;
while(todo.length){let [l,h,k]=todo.pop();n++;d=Math.max(d,k);if(cert(l,h))continue;if(h-l<=1){console.log({fail:l,h});fail++;break;}let m=(l+h)>>1;todo.push([l,m,k+1],[m,h,k+1]);}console.log({n,d,fail});
if(fail)process.exit(1);