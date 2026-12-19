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
from pivot_lift import Ring
counts=Counter();alive={}
for s in masks:
 ks=[k for k in range(9,19) if s>>(k-8)&1]
 h,E=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),11,14,8)
 c=[show(h,12).get(tuple(int(j==i) for j in range(len(ks)+1)),0) for i in range(len(ks))]
 Q=show(h,13)
 for t in lab(len(ks)):
  n=max(t,default=0)
  if n<2 or any(sum(w for w,k in zip(c,t) if k==j)%19 for j in range(1,n+1)):continue
  if not n:continue
  K=-datum(s)[1]%19
  def proj(data,w,j=0):
   R=Counter()
   for (ww,p,ex),v in data.items():
    if ww!=w:continue
    if any(ex[i] and not a for i,a in enumerate(t)) or ex[-1] and not j:continue
    z=[0]*n
    for a,e in zip(t,ex):
     if a:z[a-1]+=e
    if j:z[j-1]+=ex[-1]
    R[tuple(r%11 for r in z)]+=v*pow(K,-p,19)
   return {z:v%19 for z,v in R.items() if v%19}
  H=proj(h,13);J=Counter(proj(h,14))
  for i in range(n):
   Ec=proj(E,12,i+1)
   for u,v in H.items():
    if not u[i]:continue
    for z,w in Ec.items():
     J[tuple((a+b)%11 for a,b in zip(u,z))]-=v*u[i]*w*pow(11,-1,19)
  H2=[(z,v%19) for z,v in J.items() if v%19]
  C=Counter()
  for z,v in Q.items():
   assert not z[-1] and sum(z)==2
   g=[a for a,j in zip(t,z) for _ in range(j)]
   if min(g):C[tuple(sorted(g))]+=v
  C=[(i,j,v%19) for (i,j),v in C.items() if v%19]
  for ds in itertools.permutations(range(1,11),n-1):
   if ds[0]!=1:continue
   D=(0,0,*ds);A=[0]*11
   for i,j,v in C:A[(D[i]+D[j])%11]+=v
   counts['checked']+=1
   if all((x-A[0])%19==0 for x in A):
    counts['surviving digit 0']+=1
    B=[0]*11
    for z,w in H2:B[sum(x*y for x,y in zip(z,D[1:]))%11]+=w
    if all((x-B[0])%19==0 for x in B):
     counts['surviving digit 1']+=1
     R=Ring(11,K,(1,)*11);roots=[]
     for d in D[1:]:
      roots.append(tuple(int(i==d) if d<10 else 18 for i in range(10)))
     W={k:(j-1 if j else None) for k,j in zip(ks,t)}
     ans=R.reject(s,W,[1]*n,roots,[13]+[11]*n,6,8)
     if not ans:alive[s]=alive.get(s,0)+1;print('unresolved',s,t,ds,flush=True)
 print(s,alive.get(s,0),flush=True)
print('summary',dict(counts),'remaining masks',len(alive),flush=True)
