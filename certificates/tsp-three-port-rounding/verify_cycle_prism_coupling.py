"""Exact independent spot checks for the cycle-prism coupling arguments."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from sys import argv

def arc(k,a,b):
    return [(a+j)%k for j in range((b-a)%k)]

def check(k,mu,nu,P):
    row=[F(0)]*k
    col=[F(0)]*k
    load=[F(0)]*k
    unit=[F(0)]*k
    for (i,j),p in P.items():
        row[i]+=p
        col[j]+=p
        if i==j:
            for e in range(k):
                load[e]+=p
                if k%2==0:
                    unit[e]+=p/k
            continue
        A,B=arc(k,i,j),arc(k,j,i)
        if len(A)>len(B):
            A,B=B,A
        for e in A:
            load[e]+=p*2*F(len(A)-1,len(A))
        for e in B:
            load[e]+=p
        if k%2==0:
            unit[i]+=p/2
            unit[j]+=p/2
    if row!=mu or col!=nu or min(P.values())<0:
        raise ValueError('changed exterior margins')
    if max(load)>F(4*(k-1),3*k) or max(unit)>F(1,3):
        raise ValueError('budget exceeded')

def maximal(mu,nu):
    k=len(mu)
    P=Counter()
    A,B=mu.copy(),nu.copy()
    for i in range(k):
        p=min(A[i],B[i])
        P[i,i]=p
        A[i]-=p
        B[i]-=p
    for i,j in product(range(k),repeat=2):
        p=min(A[i],B[j])
        P[i,j]+=p
        A[i]-=p
        B[j]-=p
    return P

if argv[1:]==['--test-antipodal']:
    mu=[F(1,6)]*6
    check(6,mu,mu,{(i,(i+3)%6):F(1,6) for i in range(6)})
    raise SystemExit(0)
if argv[1:]:
    raise SystemExit('unknown argument')

def ternary(a,b):
    for x in range(10):
        z=a[0]-x
        w=b[2]-z
        u=a[1]-w
        v=b[0]-u
        y=a[2]-v
        if x+y==b[1] and min(x,z,w,u,v,y)>=0:
            return dict(zip([(0,1),(0,2),(1,2),(1,0),(2,0),(2,1)],map(lambda t:F(t,9),(x,z,w,u,v,y))))
    raise ValueError('no off-diagonal coupling')

A=[q for q in product(range(5),repeat=3) if sum(q)==9]
for a,b in product(A,repeat=2):
    check(3,[F(t,9) for t in a],[F(t,9) for t in b],ternary(a,b))
rng=Random(18437)
for k in range(4,31):
    for _ in range(20):
        M=[Counter(rng.sample(range(4*k),3*k)) for j in range(2)]
        mu,nu=([F(sum(m[4*i+j] for j in range(4)),3*k) for i in range(k)] for m in M)
        check(k,mu,nu,maximal(mu,nu))
mu=[F(t,12) for t in [1,2,2,2,2,2,1]]
P={(a,b):F(1,12) for i in range(6) for a,b in [(i,i+1),(i+1,i)]}
check(7,mu,mu,P)
W=[F(1,6),F(1,3),F(1,3),F(1,6)]
bad=[(i,i+3) for i in range(4)]
if any(6 in arc(7,*e) or len(arc(7,*e))!=3 for e in bad):
    raise ValueError('bad fixed-law analytic witness')
m=[sum(w/2 for e,w in zip(bad,W) if i in e) for i in range(7)]
if m!=mu or 7+3-2!=7*F(8,7):
    raise ValueError('nonrotational witness')
k=6
E=[]
for i in range(k):
    E.extend([(i,k+i,2*k),(i,(i+1)%k,k-1),(k+i,k+(i+1)%k,k-1),(i,2*k,2),(k+i,2*k,2)])
mincut=min(sum(w for a,b,w in E if ((mask>>a)^(mask>>b))&1) for mask in range(1,1<<(2*k)))
if mincut!=4*k:
    raise ValueError('fractional witness')
print('PASS exact recouplings, nonrotational witness, and all cuts of the six-cycle witness')
