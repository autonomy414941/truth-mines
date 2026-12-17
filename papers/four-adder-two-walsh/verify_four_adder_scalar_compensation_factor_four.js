
const S=1n<<45n, lb=(a,b)=>a*b/S,ub=(a,b)=>(a*b+S-1n)/S;
function sr(n){if(!n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(1){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
const sqmin=(l,u,c)=>{let x=l>c?l-c:u<c?c-u:0n;return lb(x,x)};
let q=[[0n,S/2n,0n,S/2n,0]],visited=0,depth=0;
while(q.length){let [a,b,c,d,k]=q.pop();visited++;depth=Math.max(depth,k);if(a+c>S/2n)continue;let den=sr(b*S)+1n+(sr(d*S)+4n)/4n, odd=(3n*S*S)/(256n*den),target=(51n*S+1999n)/2000n;if(odd>=target)continue;
let s2l=16n*a+4n*c-2n*S,s2h=16n*b+4n*d-2n*S,m=(-s2l>s2h?-s2l:s2h);let R1=sqmin(a,b,S/16n),R2=sqmin(c,d,S/4n),R3=sqmin(S-2n*(b+d),S-2n*(a+c),3n*S/8n);let e=(21n*(R1+R2))/20n+3n*R3/8n-(23n*ub(m,m)+12499n)/12500n;let x=8n*b+4n*d,y=4n*S+2n*s2h,xx=ub(x,x);let norm=xx<y?xx:y;
if(e>=ub(target-odd,norm))continue;if(k>=24)throw Error("uncertified scalar interval");if(k&1){let m=(c+d)/2n;q.push([a,b,c,m,k+1],[a,b,m,d,k+1]);}else{let m=(a+b)/2n;q.push([a,m,c,d,k+1],[m,b,c,d,k+1]);}}
console.log(JSON.stringify({visited,depth}));
