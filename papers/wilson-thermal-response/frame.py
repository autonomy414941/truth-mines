"""Exact tests for the one-plaquette commutator and arbitrary row mixing."""
from itertools import product
from math import prod
from fractions import Fraction as R
from collections import defaultdict

def mul(x,y):
    a,b,c,d=x; u,v,w,s=y
    return (a*u-b*v-c*w-d*s, a*v+b*u+c*s-d*w,
            a*w+c*u+d*v-b*s, a*s+d*u+b*w-c*v)
def conj(x):return (x[0],-x[1],-x[2],-x[3])
basis=[tuple(int(i==j) for i in range(4)) for j in range(1,4)]
ops=list(product(range(4),basis))
faces=[(1,2,-3,-4),(-2,4,1,3),(1,1,-3,-2),(2,-4,3,-1,4,2)]
def d(fn,vars,seq):
    # seq is operator order, left to right.
    terms=[[vars[abs(k)-1] for k in fn]]
    for i,a in seq[::-1]:
        terms=[v[:j]+[mul(a,v[j])]+v[j+1:] for v in terms
               for j,k in enumerate(fn) if abs(k)==i+1]
    ans=0
    for term in terms:
        x=(1,0,0,0)
        for k,y in zip(fn,term):
            x=mul(x,y if k>0 else conj(y))
        ans+=x[0]
    return ans

def check(t):
    V=[(2*t+1,3*t+1,3,2),(3,t+1,-2,3),(2,-4,t,5),(-2,2,t+1,-t)]
    # Normalize by factors from stereographic parametrization.
    def unit(x):
        q=sum(u*u for u in x)
        return (R(2*x[0]**2-q,q),)+tuple(R(2*x[0]*a,q) for a in x[1:])
    V=list(map(unit,V))
    counts=[0,0]
    for action in faces[:2]:
        from functools import lru_cache
        @lru_cache(None)
        def S(*s):return d(action,V,s)
        for test in faces[1:]:
            @lru_cache(None)
            def f(*s):return d(test,V,s)
            for i in ops:
                hx=-sum(f(j,j,i)+S(j)*f(j,i) for j in ops)
                xh=-sum(f(i,j,j)+S(i,j)*f(j)+S(j)*f(i,j) for j in ops)
                assert hx-xh==sum(S(j,i)*f(j) for j in ops)
                counts[0]+=1
                counts[1]+=int(hx-xh!=sum(S(i,j)*f(j) for j in ops))
    return counts

def rows(n,t):
    X=list(product((-1,1),repeat=n))
    p={x:R(prod(2+(a==b)+(a==1) for a,b in zip(x,x[1:]+x[:1]))) for x in X}
    Q=lambda i,x:x[:i]+(-x[i],)+x[i+1:]
    def center(f,x,i):
        y=Q(i,x)
        return p[y]*(f[x]-f[y])/(p[x]+p[y])
    vals=[{x:R(abs(sum((t+i+j)*x[j] for j in range(n))+x[i]*prod(x)))
           for x in X} for i in range(n)]
    L=0;A=0;B=0
    for i in range(n):
        row=[R((t*3+i*5+j*j)%7-3,3*n) for j in range(n)]
        r=sum(z*z for z in row)
        mix={x:sum(q*v[x] for q,v in zip(row,vals)) for x in X}
        for x in X:
            assert center(mix,x,i)**2<=r*sum(center(u,x,i)**2 for u in vals)
            L+=p[x]*center(vals[i],x,i)**2
            B+=p[x]*r*sum(center(u,x,i)**2 for u in vals)
            A+=p[x]*(vals[i][x]-mix[x])**2
    assert L<=A+B or (L-A-B)**2<=4*A*B
    return n*len(X)
if __name__=="__main__":
    print("Checks; failures when reversing the commutator order",
          tuple(map(sum,zip(*(check(t) for t in range(6))))))
    print("Row tests",sum(rows(n,t) for n in range(2,6) for t in range(10)))
