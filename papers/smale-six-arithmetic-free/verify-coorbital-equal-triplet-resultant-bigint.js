/* Dependency-free exact resultant for equal regular triplets.
 * Clear each cubic coefficient by 96(1+x^2)^2 and divide its
 * discriminant by p^2. The 6x6 determinant is the Sylvester matrix
 * in p over Z[sqrt(3)][x]. Variations in normalizations only introduce
 * factors tested to be nonzero on 0<x<1.
 */
const z=[0n,0n],unit=[1n,0n], add=([a,b],[c,d])=>[a+c,b+d],neg=a=>a.map(x=>-x),
mul=([a,b],[c,d])=>[a*c+3n*b*d,a*d+b*c],zero=a=>!a[0]&&!a[1];
const g=(a,b=0)=>[BigInt(a),BigInt(b)];
const tr=a=>{while(a.length&&zero(a.at(-1)))a.pop();return a};
const A=(a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||z,b[i]||z)));
const N=a=>a.map(neg),S=(a,b)=>A(a,N(b));
const M=(a,b)=>{if(!a.length||!b.length)return [];let r=Array(a.length+b.length-1).fill(z);for(const [i,x]of a.entries())if(!zero(x))for(const [j,y]of b.entries())if(!zero(y))r[i+j]=add(r[i+j],mul(x,y));return tr(r)};
const P=(a,n)=>Array(n).fill(a).reduce(M,[unit]),scale=(a,x,y)=>M(a,[g(x,y)]);
const X=[z,unit],C=n=>[g(n)],U=P(A(C(1),P(X,2)),2),K=M(P(X,3),S(C(1),P(X,2)));
const bA=(a,b)=>a.map((v,i)=>A(v,b[i]||[])).concat(b.slice(a.length));
const bM=(a,b)=>{let r=Array(a.length+b.length-1).fill([]);for(const [i,x]of a.entries())for(const [j,y]of b.entries())r[i+j]=A(r[i+j],M(x,y));return r};
const bP=(a,n)=>Array(n).fill(a).reduce(bM,[[unit]]);
const cM=([a,b],[c,d])=>[bA(bM(a,c),bM(b,d).map(N)),bA(bM(a,d),bM(b,c))];
const cA=([a,b],[c,d])=>[bA(a,c),bA(b,d)], cP=(a,n)=>Array(n).fill(a).reduce(cM,[[[unit]],[[]]]);
const sc=([a,b],k)=>[a.map(x=>scale(x,k)),b.map(x=>scale(x,k))];
function det(rows){
 const n=rows.length, memo=new Map();
 function rec(mask){if(!mask)return [unit];if(memo.has(mask))return memo.get(mask);
  const i=n-mask.toString(2).replace(/0/g,'').length;let r=[],sign=1;
  for(let j=0;j<n;j++)if(mask>>j&1){let t=M(rows[i][j],rec(mask^(1<<j)));r=A(r,sign===1?t:N(t));sign=-sign;}
  memo.set(mask,r);return r;}
 return rec((1<<n)-1);
}
function divide(a,b){let r=a.slice(),q=Array(a.length-b.length+1).fill(z);
 while(r.length>=b.length){let i=r.length-b.length;q[i]=r.at(-1);r=S(r,M([...Array(i).fill(z),q[i]],b));}
 return [q,r];
}
function bin(n,k){let u=1n;for(let i=1;i<=k;i++)u=u*BigInt(n-i+1)/BigInt(i);return u;}
function negs([a,b]){if(a<=0n&&b<=0n)return a!==0n||b!==0n;if(a>=0n&&b>=0n)return false;
 return a>0n?a*a<3n*b*b:a*a>3n*b*b;}
for(const A0 of [-1,1])for(const B0 of [-1,1]){
 const H=S(scale(K,A0),M(S(C(1),P(X,4)),U));
 const a=[ [scale(U,0,102*B0)], [[]] ];
 const b=[ [[],scale(M(U,P(X,3)),108)], [[],scale(U,108)] ];
 const c=[ [[],A(scale(K,144*A0),scale(H,0,-40*B0))], [[]] ];
 const d=[ [[],scale(M(U,P(X,5)),-288),scale(M(H,P(X,3)),-48)], [[],scale(U,288),scale(H,-48)] ];
 const terms=[cM(cP(b,2),cP(c,2)),sc(cM(a,cP(c,3)),-4),sc(cM(cP(b,3),d),-4),sc(cM(cP(a,2),cP(d,2)),-27),sc(cM(cM(a,b),cM(c,d)),18)];
 let [re,im]=terms.reduce(cA);if(re.slice(0,2).some(x=>x.length)||im.slice(0,2).some(x=>x.length))throw Error('p2'); while(re.length&&!re.at(-1).length)re.pop();while(im.length&&!im.at(-1).length)im.pop(); re=re.slice(2).reverse();im=im.slice(2).reverse();
 const rows=[...re.length===4&&im.length===4?[re,im]:[]].flatMap(x=>[0,1,2].map(i=>[...Array(i).fill([]),...x,...Array(2-i).fill([])]));
 if(rows.length!==6)throw Error('expected two p-cubics');
 let R=det(rows),dim=R.length-1, factors=[];
 if(dim!==165)throw Error('resultant degree');
 for(const f of [X,S(X,C(1)),A(X,C(1)),A(P(X,2),C(1))]){
  let n=0;for(;;){let [q,r]=divide(R,f);if(r.length)break;R=q;n++;}factors.push(n);
 }
 const n=R.length-1;
 if(n!==98||factors.join(',')!=='9,3,3,26')throw Error('nonvanishing factors');
 const transformed=R.map((_,k)=>R.slice(0,k+1).reduce((v,x,j)=>add(v,mul(x,[bin(n-j,k-j),0n])),z));
 if(!transformed.every(negs))throw Error("sign "+[A0,B0,n,transformed.filter(negs).length]);
 console.log({A0,B0,dim,factors,n,negativeCoefficients:n+1});
}
