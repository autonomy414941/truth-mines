from weighted_pivot import initial_forms,show
from pivot_lift_dd import DDRing
from math import comb,prod
from itertools import product
for s in (587,659):
 ks=[k for k in range(8,19) if s>>(k-8)&1]
 h,_=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*(len(ks)+1),9,10,8)
 L=show(h,10)
 a=[0]*20
 for k in range(18,1,-1):
  if k<8 or s>>(k-8)&1:a[k]=(-comb(20,k)//19-sum(comb(j,k)*a[j] for j in range(k+1,19)))%19
 g2=(comb(20,10)//19+sum(comb(k,10)*a[k] for k in range(10,19)))%19
 K=g2*pow(12,-1,19)%19;R=DDRing(9,K)
 for rr in product([0,1,9],repeat=len(ks)-2):
  V=(1,9,*rr)
  if sum(j*prod(x**e for x,e in zip(V,m)) for m,j in L.items())%19:continue
  q=[i for i,x in enumerate(V) if x==1]
  for sp in product((1,2),repeat=len(q)):
   if sp[0]!=1:continue
   tt=list(V)
   for i,j in zip(q,sp):tt[i]=j
   U=sorted(set(tt)-{0});z=[(1 if x==2 else x,) for x in U]
   W={k:U.index(y) if y else None for k,y in zip(ks,tt)}
   R.pairs=[(U.index(1),U.index(2))] if 2 in U else []
   try:r=R.reject(s,W,[1]*len(U),z,[10]+[11]*len(U)+[10]*len(R.pairs),7,8)
   except StopIteration:r='singular'
   print(s,tt,r,flush=True)
