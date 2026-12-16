'use strict';
// Exact coordinates: (a sqrt(3)+b sqrt(11), c+d sqrt(33))/432.
const pts=[[0,0,0,0],[432,0,0,0],[216,0,216,0],[216,0,-216,0],[360,0,0,72],[180,-36,180,36],[180,36,-180,36],[168,0,0,120],[84,-60,84,60],[84,60,-84,60],[-80,0,0,128],[-40,-64,-40,64],[-40,64,40,64]];
const weights=[468,935,1964,1590,1964,1964,85678,1403,10840,-374,86567,0,-6720,-935,87643,86567,0,-10279,-561,87643,87269,85678,187,10746,-842,6589,-4906,-5467,86567,0,374,0,-5467,4110,-5981,87643,86567,187,-12441,0,-4906,-2359,4110,87643,87269,468,-468,-748,-748,187,187,0,1403,0,0,1590,-748,-561,-94,-842,0,0,-374,-561,-935,1964,935,-748,19068,-561,10746,-12441,374,10840,-10279,-6720,1964,1964];
const pairs=[], classWeights=new Map(), neighbors=pts.map(()=>[]);
for(let i=1;i<pts.length;i++)for(let j=0;j<i;j++){
  const [a,b,c,d]=pts[i].map((v,k)=>v-pts[j][k]);
  const u=3*a*a+11*b*b+c*c+33*d*d,v=2*(a*b+c*d),k=u+','+v,w=weights[pairs.length];
  pairs.push([i,j]);neighbors[i].push([j,w]);classWeights.set(k,(classWeights.get(k)||0)+w);
}
if (pairs.length!==78 || classWeights.get('186624,0')!==897607) throw Error('Unit weight');
let color=[],count=0;
function partition(i,m,s){
  if(i===pts.length){count++;if(s<139883)throw Error('Partition score');return;}
  for(let j=0;j<=Math.min(2,m+1);j++){
    color[i]=j;let t=s;for(const [k,w] of neighbors[i])if(color[k]===j)t+=w;
    partition(i+1,Math.max(m,j),t);
  }
}
partition(0,-1,0);
if(count!==265721)throw Error('Partition count');

const C=10n**12n,U=65536n,T=432n**2n*C,D=4n*T*U*U,K=5744562646538n;
if(!(K*K<33n*C*C && (K+1n)**2n>33n*C*C))throw Error('Square root interval');
const caps=[[559872,0,760,1733],[279936,-31104,1166,737],[279936,31104,799,1568],[62208,0,1317,578],[217728,31104,829,1458],[217728,-31104,1479,458],[684288,0,723,1915],[528768,-51840,949,1113],[528768,51840,690,2105],[228096,0,952,1106],[300672,-51840,2839,125],[1327104,0,613,2667],[850176,-55296,770,1690],[850176,55296,633,2502],[442368,0,806,1540],[407808,55296,713,1972],[407808,-55296,1200,696]];
const terms=[];
let tail=102393000n,lip=102393000n,at0=-102393n;
for(const [a,b,q,slope] of caps){
  const w=BigInt(classWeights.get(a+','+b)||0);
  const d=BigInt(a)*C+BigInt(b)*K, err=BigInt(Math.abs(b));
  if((d-err)*BigInt(q)**4n<=T*1000n**4n)throw Error('Tail coefficient');
  if((d+err)*1000n**2n>=T*BigInt(slope)**2n)throw Error('Lipschitz coefficient');
  if((d-err)*1000n<=15n*T || err>60000n)throw Error('Distance substitution bounds');
  const m=w<0n?-w:w;
  tail+=m*BigInt(q);lip+=m*BigInt(slope);at0+=w;terms.push([d,w]);
}
for(const [k,w] of classWeights)if(w!==0&&k!=='186624,0'&&!caps.some(([a,b])=>k===a+','+b))throw Error('Missing length class');
if(tail>=426000000n||lip>=510000000n||at0!==43789n)throw Error('Aggregate bounds');
if(426000n**2n*200n>=44000n**2n*60n*314n)throw Error('Tail comparison');
terms.push([T,-102393n]);

const fact=[1n];for(let i=1;i<=256;i++)fact.push(fact.at(-1)*BigInt(i));
const series=m=>Array.from({length:m+1},(_,i)=>(i%2?-1n:1n)*D**BigInt(m-i)*(fact[m]/fact[i])**2n);
const A=series(256),B=series(255),DA=D**256n*fact[256]**2n,DB=D**255n*fact[255]**2n,W=DA*DB;
function H(C,z){let v=0n;for(let i=C.length-1;i>=0;i--)v=v*z+C[i];return v;}
function Q(j){const z=j*j;let p=0n,n=0n;for(const [d,w] of terms)if(w>0n)p+=w*H(A,d*z);else n+=w*H(B,d*z);return DB*p+DA*n;}
const stack=[[0n,60n*U]];let intervals=0;
while(stack.length){
  const [a,b]=stack.pop(),m=(a+b)/2n,r=b-m,v=Q(m);intervals++;
  if(100n*U*v+510000n*100n*r*W<=4399999n*U*W)continue;
  if(b-a<=1n)throw Error('Bessel interval at '+m);
  stack.push([a,m],[m,b]);
}
if(14393n*74997n<=7151n*150000n)throw Error('Final rational improvement');
console.log('PASS: '+count+' canonical colorings and '+intervals+' exact Bessel interval checks.');
