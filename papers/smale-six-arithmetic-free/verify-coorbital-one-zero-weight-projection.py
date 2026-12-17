#!/usr/bin/env python3
"""Exact resultant for the one-zero-weight coorbital contact."""
import sympy as s

u,d=s.symbols("u d")
i=s.I
p=u+1+i
q=(1+i)*u+i
r=i*u
a=(u**2+1)**3-i*(u**2-1)**3
for b in (p,q,r,u**2-1,u**2+1):
    assert s.Poly(a,u,extension=i).gcd(s.Poly(b,u,extension=i)).degree()==0
g=13*d**4-88*d**3+242*d**2-320*d+169
f=(d**2-2*d-1)*g
assert s.expand(s.resultant(a,d*p*r-q**2,u)-2*i*f)==0
assert s.Poly(g,d).count_roots(-s.oo,s.oo)==0
assert s.Poly(f,d).gcd(s.Poly(s.diff(f,d),d)).degree()==0
print("zero-weight contact projection: two real and four nonreal simple points")
