"""First computational sweep of exact multiplicity nine, shallow masks."""
from itertools import product
from math import comb
from pivot_lift import Ring
from weighted_pivot import initial_forms,show
import sys

def datum(s):
    g=[0]*20
    for k in range(18,1,-1):
        if k<9 or s>>(k-9)&1:
            g[k]=(-comb(20,k)//19-sum(comb(j,k)*g[j] for j in range(k+1,19)))%19
    return (1+sum((j-1)*g[j] for j in range(2,19)))%19,(comb(20,9)//19+sum(comb(j,9)*g[j] for j in range(9,19)))%19

masks=[s for s in range(0,1024,2) if datum(s)[0]==0 and datum(s)[1]]
assert len(masks)==23
for s in map(int,sys.argv[1:]):
    assert s in masks
    L=datum(s)[1]
    R=Ring(10,-L,(1,0,1))
    F=lambda a,b:R.fmul(a,b)
    def powf(v,n):
        x=(1,0)
        for _ in range(n):x=F(x,v)
        return x
    mu=[v for v in product(range(19),repeat=2) if powf(v,10)==(1,0)]
    assert len(mu)==10
    ks=[k for k in range(9,19) if s>>(k-9)&1]
    h,q=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),10,11,9)
    h0=show(h,11);c0=[]
    for i in range(len(ks)):
        c0.append(next((v for k,v in h0.items() if k[i]),0))
    n=0;found=[]
    for i in range(len(ks)):
        for T in product([(0,0),*mu],repeat=len(ks)-i-1):
            V=[(0,0)]*i+[(1,0)]+list(T)
            if any(sum(x[j]*v for x,v in zip(V,c0))%19 for j in (0,1)):continue
            n+=1
            U=sorted(set(V)-{(0,0)})
            W={k:U.index(v) if any(v) else None for k,v in zip(ks,V)}
            E=R.reject(s,W,[1]*len(U),U,[11]+[10]*len(U),4,9)
            if not E:found.append(V)
    print(s,len(ks),n,found,flush=True)
