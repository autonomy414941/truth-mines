from itertools import product
from collections import Counter
from weighted_pivot import initial_forms
from mult7_fast_field import HasseDDRing
for M,g in ((367,17),(1455,10),(3183,7)):
 ks=[k for k in range(7,19) if M>>(k-7)&1];n=len(ks)
 H,E=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*(n+1),8,16,7)
 for typ,f0 in (('plus',(0,1)),('minus',(0,1)),('II',(16,9,9,1))):
  d=len(f0)-1;F=HasseDDRing(1,1,f0);Z=(0,)*d;O=(1,*Z[1:])
  def sc(n,x=O):return F.fadd(Z,x,n)
  def pw(x,k):
   o=O
   for i in range(k):o=F.fmul(o,x)
   return o
  if typ=='II':
   r=(0,1,0);roots=[Z,O,r,pw(r,19),pw(r,19**2)]
   low=[O,O,Z,O]
  else:
   roots=[sc(i) for i in (0,1,18,4,15)]
   low=[O,Z,sc(1 if typ=='plus' else 18),Z]
  V=tuple
  def ev(P,w,j,r):
   q=Z
   for (W,t,A),c in P.items():
    if t==1 and W==w and A[-1]==j:
     v=O
     for u,k in zip(r,A):v=F.fmul(v,pw(u,k))
     q=F.fadd(q,v,c)
   return q
  C=Counter()
  for r0 in product(roots,repeat=n-4):
   r=[*low,*r0]
   if any(ev(H,9,0,r)) or any(ev(H,10,0,r)):continue
   s1=ev(E,14,5,r);g6=ev(E,14,6,r)
   cv=F.fadd(sc(2 if typ=='II' else 7 if typ=='plus' else 14,s1),g6,8 if typ=='II' else 3)
   j=2
   if not any(cv):
    if any(ev(H,11,0,r)):continue
    g51=ev(E,15,5,r);g61=ev(E,15,6,r);g7=ev(E,15,7,r)
    cv=F.fadd(F.fadd(sc(2 if typ=='II' else 7 if typ=='plus' else 14,g51),g61,8 if typ=='II' else 3),g7,6 if typ=='II' else 13 if typ=='plus' else 7)
    j=3
   fac=70 if typ=='II' else -84
   if any(cv):
    K= [cv,sc(-fac*g,F.finv(cv))]
   else:K=[]
   print('layout',M,typ,j,r0,'source',cv,'scales',K,flush=True)
   C[j,any(cv)]+=1
  print(M,typ,dict(C),flush=True)
