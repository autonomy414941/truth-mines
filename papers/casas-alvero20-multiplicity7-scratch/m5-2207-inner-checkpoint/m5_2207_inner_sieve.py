from mult7_fast_field import HasseDDRing as Field
from math import comb
for l in open('m5-weighted-inner-profiles.log'):
 if not l.startswith('PROFILE '):continue
 n,*v=map(int,l.split()[1:]);G=tuple(v[:n+1]);p=v[n+1:];a,b,c,d,e,*q=[tuple(p[j:j+n]) for j in range(0,len(p),n)]
 R=Field(1,1,G);z=(0,)*n;o=(1,)+z[1:];ad=R.fadd;mu=R.fmul
 def sc(k):return ad(z,o,k)
 def pw(v,k):
  r=o
  for _ in range(k):r=mu(r,v)
  return r
 def trim(A):
  while A and not any(A[-1]):A.pop()
  return A
 def gcd(A,B):
  A=trim(A[:]);B=trim(B[:])
  while B:
   W=R.finv(B[-1])
   while len(A)>=len(B):
    h=len(A)-len(B);v=mu(A[-1],W)
    for j,y in enumerate(B):A[h+j]=ad(A[h+j],mu(v,y),-1)
    trim(A)
   A,B=B,A
  if not A:return []
  k=R.finv(A[-1]);return [mu(k,a) for a in A]
 # r and u are roots of P(X)=X E(X), center allowed
 P=[z]+q
 A=ad(z,e,7);B=sc(13);V=[z]*len(P)
 for j,coef in enumerate(P):
  for k in range(j+1):V[k]=ad(V[k],mu(coef,mu(pw(A,j-k),pw(B,k))),comb(j,k))
 g=gcd(P,V)
 print('profile',n,G,(a,b,c,d,e),'gcd',len(g)-1,g,'simple',len(gcd(q,[mu(sc(j),y) for j,y in enumerate(q)][1:]))==1,flush=True)
