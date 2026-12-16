#!/usr/bin/env python3
"""Exact nondivisibility checks for the common-phase stationary curves."""
import sympy as sp
T,U,x=sp.symbols("T U x")
t=(sp.Integer(1),T,U)
edges=((0,1),(0,2),(1,2))
nums=[(t[i]**2+t[j]**2)*t[i]**3*t[j]**3 for i,j in edges]
dens=[(t[i]**2-t[j]**2)**2 for i,j in edges]
Y=[nums[i]*sp.prod(dens[j] for j in range(3) if i!=j) for i in range(3)]
curves=[sp.Poly(Y[0]+a*Y[1]+b*Y[2],T,U,domain=sp.ZZ)
        for a,b in [(1,1),(1,-1),(-1,1),(-1,-1)]]
# The two rational moment coordinates and their quartic identity.
B=T**2*(U**3-1)/(T**3-U**3)
C=U**2*(1-T**3)/(T**3-U**3)
assert sp.cancel(1+B*T+C*U)==0
assert sp.cancel(1+B/T**2+C/U**2)==0
assert sp.cancel((T*T+B)*(1+B*T)**2+C**3*T*T)==0
p=101
for i,(curve,(t0,u0,b0,c0)) in enumerate(zip(curves,
        [(2,6,25,42),(3,40,71,30),(3,34,61,54),(2,95,34,62)])):
    content,factors=curve.factor_list()
    assert abs(content)==1
    assert len(factors)==1 and factors[0][1]==1
    assert factors[0][0].total_degree()==16
    assert int(curve.eval({T:t0,U:u0}))%p==0
    assert len({0,1,t0*t0%p,u0*u0%p})==4
    d=(t0**3-u0**3)%p
    assert d and b0*c0%p and (b0*b0+c0*c0)%p
    assert b0*d%p==t0*t0*(u0**3-1)%p
    assert c0*d%p==u0*u0*(1-t0**3)%p
    f=sp.Poly((x*x+b0)*(1+b0*x)**2+c0**3*x*x,x,modulus=p)
    g=f.exquo(sp.Poly(x-t0,x,modulus=p))
    h=sp.Poly(1,x,modulus=p)
    assert g.degree()==3
    for part in curves:
        r=sp.Poly(part.as_expr().subs({T:x,U:-(1+b0*x)*pow(c0,-1,p)}),
                  x,modulus=p)
        assert r.degree()==16
        h=(h*r).rem(g)
    assert h.gcd(g).degree()==0
    print(f"curve {i+1}: degree 16, irreducible; mod 101 resultant nonzero")
