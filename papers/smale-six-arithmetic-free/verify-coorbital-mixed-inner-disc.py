#!/usr/bin/env python3
"""Exact rational contours on the inner d-disc; author verification."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb

F = [(4,1,-2),(3,0,1),(3,1,14),(3,2,-23),(2,2,71),
     (2,3,-63),(1,0,12),(1,1,-35),(1,2,42),(1,3,-27),
     (2,0,-7),(2,1,-13),(0,1,-2)]

def cm(a,b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

def cp(a,n):
    z=(Q(1),Q(0))
    for _ in range(n):
        z=cm(z,a)
    return z

def contour(table, centre, radius, param):
    coeff=defaultdict(lambda:(Q(0),Q(0)))
    for e,n,v in table:
        assert e>=0
        for j in range(n+1):
            t=cp(centre,n-j)
            a=coeff[e,j]
            coeff[e,j]=tuple(x+v*comb(n,j)*y for x,y in zip(a,t))
    lead=max(map(abs,coeff.pop((0,1))))*radius
    rest=sum((abs(x)+abs(y))*param**e*radius**j
             for (e,j),(x,y) in coeff.items())
    assert lead>rest

e,r,l=Q(".001"),Q(".004"),Q(".2721655")
D=e*e
assert 2*r<l
for c in [0,l,-l]:
    contour([(1+2*a-b,b,k) for a,b,k in F],(Q(0),c),r,e)
contour([(a+b-1,b,k) for a,b,k in F],(Q(6),Q(0)),Q(".01"),D)
assert e**3*Q("6.01")<r
t=e
assert t*t>t**3+D**2*Q("6.01")*t+D**3*Q("6.01")**2
assert 9*t*t<Q(".00001")
assert e*(l+r)<Q(".0003")
assert abs(l*l-Q(2,27))+2*l*r+r*r<Q(".0023")
R=Q(".02")
assert Q(".57")**2<Q(1,3)<Q(".58")**2
assert Q(1,3)+Q(".58")+R<1
assert Q(".57")-Q(1,3)>2*R
assert Q(".57")>2*R
assert R*(Q(".57")-R)**2>Q(".0003")+Q(".0023")
assert 2*Q(1,2**21)**2<D*D
print("Exact inner d-disc contours and three half-plane reconstructions pass")
