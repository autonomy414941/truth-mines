from collections import defaultdict
from math import comb
from pathlib import Path
for l in Path('mult7-shallow.in').read_text().splitlines()[1:]:
 M,K,n,*v=map(int,l.split());ks=v[:n];J={k:i for i,k in enumerate(ks)};C=v[n:2*n];Qs=v[2*n:];Z=(0,)*n
 def add(A,B,a=1):
  r=defaultdict(int,A)
  for k,v in B.items():r[k]=(r[k]+a*v)%19
  return {k:v for k,v in r.items() if v}
 def push(A,k,l,a=1):
  if k not in J:return add({},A,a)
  o=J[k];r=defaultdict(int)
  for k,v in A.items():
   for j in range(min(l,3-sum(k))+1):
    z=list(k);z[o]+=j;z=tuple(z)
    r[z]=(r[z]+a*v*comb(l,j))%19
  return {k:v for k,v in r.items() if v}
 A={}
 for k in range(18,1,-1):
  r={}
  if k<7 or k in J:
   r=push({Z:1},k,20-k,-comb(20,k)//19)
   for j in range(k+1,19):r=add(r,push(A[j],k,j-k),-comb(j,k))
  A[k]=r
 H={Z:1}
 for j in range(2,19):H=add(H,A[j],j-1)
 G=[]
 for i in range(3):
  k=7+i;r={Z:comb(20,k)//19%19}
  for j in range(k,19):r=add(r,A[j],comb(j,k))
  G.append(r)
 assert H.get(Z,0)==0 and (K+G[0].get(Z,0))%19==0
 B=(G[1].get(Z,0)+K)%19
 raw={k:v for k,v in H.items() if sum(k)==2}
 for i in range(n):
  t=tuple(int(j==i) for j in range(n));assert H.get(t,0)==C[i]
  for j in range(n):
   q=tuple(int(k==i)+int(k==j) for k in range(n))
   assert (raw.get(q,0)-(B*pow(12*K,-1,19)*C[i] if i==j else 0))%19==Qs[i*n+j] if j>=i else Qs[i*n+j]==0
 G0L=[G[0].get(tuple(int(i==j) for i in range(n)),0) for j in range(n)]
 G1L=[G[1].get(tuple(int(i==j) for i in range(n)),0) for j in range(n)]
 print(M,K,n,*C,*G0L,*G1L,G[1].get(Z,0),G[2].get(Z,0))
 for e0,D in [(2,raw),(2,G[0]),(3,H)]:
  T=[(k,v) for k,v in D.items() if sum(k)==e0];print(len(T))
  for k,v in T:print(v,*[i for i,j in enumerate(k) for _ in range(j)])

