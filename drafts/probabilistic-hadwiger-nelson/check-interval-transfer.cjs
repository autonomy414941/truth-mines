'use strict';
// Reconstruct Exoo's finite interval graph and check the rational cloud margins.
// This script does not emit the much larger mixed-constraint lift.
const P = [];
for (let j = 0; j <= 14; j++)
  for (let i = Math.ceil(-j / 2); i <= Math.floor(13 - j / 2); i++)
    P.push([i, j]);
const E = [];
for (let i = 0; i < P.length; i++) for (let j = 0; j < i; j++) {
  const a = P[i][0] - P[j][0], b = P[i][1] - P[j][1];
  const n = a*a + a*b + b*b;
  if (n >= 25 && n <= 43) E.push([j,i]);
}
if (P.length !== 203 || E.length !== 3979) throw Error('Wrong graph');
const D = 200000000n;
const X = P.map(([i,j]) => [20100000n*BigInt(2*i+j), 34814205n*BigInt(j)]);
for (const [i,j] of E) {
  const a=X[i][0]-X[j][0], b=X[i][1]-X[j][1], q=a*a+b*b;
  if (q <= (D+60000n)**2n || q >= (D*33n/25n-60000n)**2n)
    throw Error('Insufficient distance margin');
}
const C = Array.from({length:13}, (_,m)=>[m,m*m]);
for (let i=0;i<C.length;i++) for(let j=0;j<i;j++) {
  const [x,y]=C[i], [a,b]=C[j];
  if ((x-a)**2+(y-b)**2 >= 145**2) throw Error('Cloud diameter');
  for (let l=0;l<j;l++) {
    const [c,d]=C[l];
    if (Math.abs((x-a)*(b-d)-(y-b)*(a-c))<2) throw Error('Cloud determinant');
  }
}
for (const [a,b] of C) if (a*a+b*b>=145**2) throw Error('Cloud radius');
if (2n*10n**9n<=4n*435n*10n**6n) throw Error('Centroid margin');
const q=5n*10n**35n, N=32n*105n**3n*q;
const numPairs=BigInt(E.length)*286n**2n;
const bound=203n*13n+4n*numPairs*(N+1n);
if (bound>=10n**53n) throw Error('Witness size ceiling');
if (process.argv[2]==='--cnf') {
  const p=(i,c)=>6*i+c+1, F=[];
  for (let i=0;i<P.length;i++) {
    F.push(Array.from({length:6},(_,c)=>p(i,c)));
    for (let c=0;c<6;c++) for(let d=0;d<c;d++) F.push([-p(i,c),-p(i,d)]);
  }
  for (const [i,j] of E) for(let c=0;c<6;c++) F.push([-p(i,c),-p(j,c)]);
  console.log(`p cnf ${6*P.length} ${F.length}`);
  for (const cl of F) console.log(cl.join(' ')+' 0');
} else {
  console.log(JSON.stringify({vertices:P.length,edges:E.length,cloudPairChoices:String(numPairs),witnessUpperBound:String(bound)}));
}
