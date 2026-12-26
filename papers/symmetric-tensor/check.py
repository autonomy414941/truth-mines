#!/usr/bin/env python3
"""Exact checks of the Chebyshev identity and the pole margin for all tested ranks."""
from collections import Counter
from fractions import Fraction as Q
from random import Random
import sympy as sp

def step(d):
    out = Counter()
    for i, a in d.items():
        if i:
            out[i-1] += a
        out[i] += (2 if i else 1)*a
        out[i+1] += a
    return out
def twice(d):
    return step(step(d))
def prod(i,j):
    return range(abs(i-j),i+j+1)
one = Counter({0:1})
x2 = twice(one)
x4 = twice(x2)
assert list(x2[j] for j in range(3)) == [2,3,1]
assert [x4[j] for j in range(5)] == [14,28,20,7,1]

def pole(m):
    p = Counter(range(m+1))
    c = twice(p)
    w = c.copy()
    w.subtract({j:2*r for j,r in x2.items()})
    z = Counter({j:16 for j in p})
    for j,r in [(0,-14),(1,-8),(2,-2),(m-1,-1),(m,-5),(m+1,5),(m+2,1)]:
        z[j] += r
    assert z == w
    g = range(m+2,m+6)
    b = Counter(k for i in g for j in g for k in prod(i,j))
    assert b[0]==4 and b[2]==14 and b[3]==16
    assert b[m+1] >= 14 and b[m+2]==16
    t = Q(3,7) if m==1 else Q(5,8)
    v = twice(c)
    coeff = {k: 16384*p[k] - 2*w[k] + t*b[k] + Q(v[k],1024) for k in range(2*m+11)}
    assert min(coeff.values()) >= 0 and max(coeff.values())<=16410 and max(c.values())<=16
    assert v[0] <= 70
    gap = 32768-(coeff[0]+16384)
    assert gap>Q(1,5)
    return len(coeff),gap

def u(a,n):
    b,c = 1,a
    for _ in range(n):
        b,c = c,a*c-b
        if isinstance(a,sp.Basic):
            c=sp.expand(c)
    return b
s = sp.Symbol('s')
for n in range(1,29):
    assert sp.expand((4-s**2)*u(s,n)**2+(s*u(s,n)-2*u(s,n-1))**2-4)==0
for m in range(1,12):
    assert sp.expand(sum(u(s,2*i) for i in range(m+1))-u(s,m)**2)==0

cases=[pole(m) for m in list(range(1,257))+[511,1023,4096]]
print(len(cases),'ranks,',sum(c[0] for c in cases),'coefficients, least pole margin',min(c[1] for c in cases))
rng=Random(1729)
for _ in range(6000):
    m,n,l=[rng.randint(1,8) for i in range(3)]
    a,b,c=[Q(rng.randint(-35,35),8) for i in range(3)]
    x,y,z=a*a,b*b,c*c
    v=u(a,m)
    w=u(b,n)*u(c,l)
    P,Q0,Z=v*v,w*w,-abs(v*w)
    R=P+Q0+2*Z
    assert (4-y-z)*Q0<=4
    assert 16384*R+x*x*P*(y+z-2)-2*x*x*(P-2)+x**4*P/1024 >= 0
print("Chebyshev identities and 6000 exact pointwise tests passed.")
