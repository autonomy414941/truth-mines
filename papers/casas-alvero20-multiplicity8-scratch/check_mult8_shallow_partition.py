from math import comb
from weighted_pivot import initial_forms,show
import itertools
def datum(s):
 a=[0]*20
 for k in range(18,1,-1):
  if k<8 or s>>(k-8)&1:
   a[k]=(-comb(20,k)//19-sum(comb(j,k)*a[j] for j in range(k+1,19)))%19
 return (1+sum((j-1)*a[j] for j in range(2,19)))%19,(comb(20,8)//19+sum(comb(j,8)*a[j] for j in range(8,19)))%19
masks=[s for s in range(0,2048,2) if datum(s)[0]==0 and datum(s)[1]]
assert len(masks)==67
from collections import Counter
counts=Counter();examples={}
for s in masks:
 ks=[k for k in range(9,19) if s>>(k-8)&1]
 h,_=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),11,12,8)
 assert not show(h,11)
 L=show(h,12)
 c=[L.get(tuple(int(j==i) for j in range(len(ks)+1)),0) for i in range(len(ks))]
 def lab(n,m=0):
  if not n:yield ();return
  for i in range(m+2):
   for t in lab(n-1,max(m,i)):yield (i,)+t
 q=Counter()
 for t in lab(len(ks)):
  n=max(t,default=0)
  if all(sum(w for w,k in zip(c,t) if k==j)%19==0 for j in range(1,n+1)):q[n]+=1
 counts.update(q)
 examples[s]=q
print('zero-sum partitions by number of actual noncentral witnesses:',sorted(counts.items()))
print('masks with every layout having at most 1:',len([s for s,q in examples.items() if max(q)<=1]))
print('nontrivial masks',[(s,dict(q)) for s,q in examples.items() if max(q)>1],flush=True)
