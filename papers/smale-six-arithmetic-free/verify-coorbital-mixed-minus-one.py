#!/usr/bin/env python3
"""Exact Rouché bounds used in the wide d=-1 local chart."""
from fractions import Fraction as Q
import sympy as s

h, v, k, d = s.symbols("h v k d")
F = (-2*k*d**4+(1+14*k-23*k*k)*d**3+(-7-13*k+71*k*k-63*k**3)*d*d
     +(12-35*k+42*k*k-27*k**3)*d-2*k)
rows = [
    [0, 0, -56, -36],
    [0, 0, 128, 99],
    [0, 24, -49, -63],
    [0, -24, -23, 0],
    [-2, -2, 0, 0],
]
assert s.expand(F.subs({d:-1+h,k:1+v})-sum(
    c*h**i*v**j for i,row in enumerate(rows) for j,c in enumerate(row))) == 0
H = Q(1, 200)
r = H*H
assert sum(abs(c)*H**i*r**j for i,row in enumerate(rows) if i
           for j,c in enumerate(row)) < (56-36*r)*r*r
a = -Q(5,9)
g = s.Poly(F.subs({d:-1+h,k:s.Rational(a)+v}),h,v)
assert g.as_expr().subs(h,0) == s.expand(-36*v*(v+s.Rational(a)-1)**2)
assert sum(abs(c)*H**i*H**j for (i,j), c in g.terms() if i
           ) < 36*H*(1-a-H)**2
u = Q(1,8)
e1 = H + (1+H)*r
e0 = H + (1+H)*r*(2+r)
assert e1*(1+u)+e0 < min(u*u*(2-u),u*(2-u)**2)
assert u*u < Q(1,2)
assert Q(-.5555555555555557) < a < Q(-.5555555555555554)
lo,hi,y=map(Q,[-1.0035,-.9965,.0035])
assert max((lo+1)**2,(hi+1)**2)+y*y < H*H
assert lo < -1-Q(.00349) < -1+Q(.00349) < hi and Q(.00349)<y
print("d=-1 cluster and transfer inequalities verified")
