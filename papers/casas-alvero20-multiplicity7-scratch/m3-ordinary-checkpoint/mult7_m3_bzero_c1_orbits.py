from itertools import product
from sys import stderr
for row in open('mult7-m3-bczero-seed.in').read().splitlines()[1:]:
 m,g,n,*z=map(int,row.split());
 if m==4071:continue
 ks=z[:n];w=z[n:2*n];I=[i for i in range(3,n) if w[i]];J=[i for i in range(3,n) if not w[i]];out=0
 for v in product(range(13),repeat=len(I)):
  wn=[0]*13;wn[1]=w[2]
  for i,r in zip(I,v):wn[r]+=w[i]
  if any(x%19 for x in wn[1:]):continue
  for t in product(range(13),repeat=len(J)):
   q=[1,0,1]+[0]*(n-3)
   for i,r in zip(I,v):q[i]=r
   for i,r in zip(J,t):q[i]=r
   if next((j for j in q if j>=2),2)!=2:continue
   print(m,1,g,n,*ks,*q);out+=1
 print(m,out,file=stderr)
