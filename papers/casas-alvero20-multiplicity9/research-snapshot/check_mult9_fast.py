"""Fast first-digit compatibility for the larger shallow allocations."""
from itertools import product
from math import comb
from pivot_lift import Ring
from weighted_pivot import initial_forms
from check_mult9_shallow import datum
def mul(a,b):return ((a[0]*b[0]-a[1]*b[1])%19,(a[0]*b[1]+a[1]*b[0])%19)
def add(a,b,c=1):return ((a[0]+c*b[0])%19,(a[1]+c*b[1])%19)
def pw(a,n):
 v=(1,0)
 for _ in range(n):v=mul(v,a)
 return v
def inv(a):
 d=pow((a[0]*a[0]+a[1]*a[1])%19,-1,19)
 return a[0]*d%19,-a[1]*d%19
def evaluate(F,V):
 v=(0,0)
 for c,m in F:
  u=(c,0)
  for z,k in zip(V,m):
   if k:u=mul(u,pw(z,k))
  v=add(v,u)
 return v
def choose(F,i,K):
 return [(c*pow(K,1-v,19)%19,m) for (w,v,m),c in F.items() if w==i]
for s in (742,778,790,816,842,996):
    L=datum(s)[1];K=-L
    R=Ring(10,K,(1,0,1));mu=[v for v in product(range(19),repeat=2) if pw(v,10)==(1,0)]
    ks=[k for k in range(9,19) if s>>(k-9)&1]
    h,q=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),10,12,9)
    H0,H1=[choose(h,n,K) for n in (11,12)]
    E1=choose(q,11,K)
    hcoeff=[next((c for c,m in H0 if m[i]),0) for i in range(len(ks))]
    n0=n1=0;found=[]
    for i in range(len(ks)):
        for T in product([(0,0),*mu],repeat=len(ks)-i-1):
            V=[(0,0)]*i+[(1,0)]+list(T)
            if any(sum(x[j]*v for x,v in zip(V,hcoeff))%19 for j in (0,1)):continue
            n0+=1
            F=evaluate(H1,V)
            for j,v in enumerate(V):
                if not any(v) or not hcoeff[j]:continue
                dq=mul((10*K%19,0),pw(v,9))
                u=mul(evaluate(E1,(*V,v)),inv(dq))
                F=add(F,u,-hcoeff[j])
            if any(F):continue
            n1+=1
            U=sorted(set(V)-{(0,0)})
            W={k:U.index(v) if any(v) else None for k,v in zip(ks,V)}
            E=R.reject(s,W,[1]*len(U),U,[11]+[10]*len(U),4,9)
            if not E:found.append(V)
    print(s,n0,n1,found,flush=True)
