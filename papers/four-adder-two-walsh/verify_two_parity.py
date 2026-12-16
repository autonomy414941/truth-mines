"""Exact certificate: h=4, a=3/2, two distinct Walsh supports of degree >=2."""
from itertools import product
from math import factorial
from collections import defaultdict, Counter
from functools import lru_cache

Z=(0,0)
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def mul(a,b): return (a[0]*b[0]+6*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sign(q):
    a,b=q
    if a>=0 and b>=0: return int(q!=Z)
    if a<=0 and b<=0: return -1
    return (1 if a*a>6*b*b else -1)*(1 if a>0 else -1)
def mag(q): return q if sign(q)>=0 else (-q[0],-q[1])
def flip(n,k): return factorial(n)//factorial(n-k)

V=((6,6,6,6,6),(6,3,0,-3,-6),(6,0,-2,0,6),(6,-3,0,3,-6),(6,-6,6,-6,6))
@lru_cache(None)
def moment(ids):
    q=Z
    for row,wt in zip(V,((1,0),(8,0),(0,6),(8,0),(1,0))):
        c=6**(3-len(ids))
        for i in ids: c*=row[i]
        q=add(q,mul(wt,(c,0)))
    return q  # common denominator 216*(18+6 sqrt(6))
@lru_cache(None)
def power(q,k):
    return (1,0) if k==0 else mul(q,power(q,k-1))

terms=[(i,j,factorial(4)//(factorial(i)*factorial(j)*factorial(4-i-j)))
       for i in range(5) for j in range(5-i) if i+j]
P=Counter()
for k,factor in [(1,24),(2,6),(3,-1)]:
    for t in product(terms,repeat=k):
        i=sum(v[0] for v in t); j=sum(v[1] for v in t)
        if i%2 or j%2: continue  # independent reflection symmetry
        g=factor
        for _,_,c in t: g*=c
        base=tuple(moment(tuple(sorted(v[0]*s+v[1]*t0 for v in t)))
                   for s,t0 in ((1,0),(0,1),(1,1)))
        P[i,j,base]+=g
# Coefficients of the cubic lower polynomial, with common factor 16 removed.
checks=[]
for i in range(13):
    for j in range(13-i):
        if i<2 and j<2: continue
        checks.append([(r,c*flip(i,p)*flip(j,q)*(factorial(12)//flip(12,p+q)))
                      for (p,q,r),c in P.items() if c and p<=i and q<=j])

def check(C,n,live):
    G=defaultdict(lambda:Z)
    for r,k in C:
        key=tuple(mag(q) if varied else Z for q,varied in zip(r,live))
        w=(k,0)
        for q,e in zip(r,n): w=mul(w,power(q,e))
        G[key]=add(G[key],w)
    pos=[[r,w] for r,w in G.items() if sign(w)>0]
    neg=[([j for j,(t,_) in enumerate(pos)
            if all(sign(sub(u,v))>=0 for u,v in zip(t,r))],mag(w))
         for r,w in G.items() if sign(w)<0]
    for choices,need in sorted(neg,key=lambda pair:len(pair[0])):
        for j in choices:
            qty=need if sign(sub(need,pos[j][1]))<=0 else pos[j][1]
            pos[j][1]=sub(pos[j][1],qty)
            need=sub(need,qty)
            if sign(need)==0: break
        if sign(need)>0: return False
    return any(sign(w)>0 for _,w in pos)

counts=Counter()
for x,y,z in product(range(6),repeat=3):
    if x+y<1 or x+z<2 or y+z<2: continue
    n=(x,y,z)
    live=tuple(k>=4 for k in n)
    for C in checks:
        if not check(C,n,live):
            raise RuntimeError(("Bernstein coefficient failed", n, counts[any(live)], C))
        counts[any(live)]+=1
if (counts[False], counts[True]) != (3741,12006):
    raise RuntimeError(("unexpected verification counts", counts))
print(dict(counts))
