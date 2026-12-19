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
def lab(n,m=0):
 if not n:yield ();return
 for i in range(m+2):
  for t in lab(n-1,max(m,i)):yield (i,)+t
from collections import Counter
counts=Counter();alive={}
for s in masks:
 ks=[k for k in range(9,19) if s>>(k-8)&1]
 h,_=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),11,13,8)
 c=[show(h,12).get(tuple(int(j==i) for j in range(len(ks)+1)),0) for i in range(len(ks))]
 Q=show(h,13)
 for t in lab(len(ks)):
  n=max(t,default=0)
  if n<2 or any(sum(w for w,k in zip(c,t) if k==j)%19 for j in range(1,n+1)):continue
  C=Counter()
  for z,v in Q.items():
   assert not z[-1] and sum(z)==2
   g=[a for a,j in zip(t,z) for _ in range(j)]
   if min(g):C[tuple(sorted(g))]+=v
  C=[(i,j,v%19) for (i,j),v in C.items() if v%19]
  for ds in itertools.permutations(range(1,11),n-1):
   D=(0,0,*ds);A=[0]*11
   for i,j,v in C:A[(D[i]+D[j])%11]+=v
   counts['checked']+=1
   if all((x-A[0])%19==0 for x in A):
    counts['surviving']+=1;alive[s]=alive.get(s,0)+1
 print(s,alive.get(s,0),flush=True)
print('summary',dict(counts),'remaining masks',len(alive),flush=True)
