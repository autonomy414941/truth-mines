#!/usr/bin/env python3
"""Exact first and second local energy derivatives at zero-weight contacts."""
import sympy as s

i=s.I
a,b=s.symbols("a b")
def Y(a,b):
    return (a*a+b*b)*a**3*b**3/(a*a-b*b)**2

P=Y(a,1)+Y(a,b)+Y(1,b)
def simple(x):
    return s.simplify(s.expand_complex(x))

for sign in (-1,1):
    for amp in ((1+s.sqrt(3))/2,(s.sqrt(3)-1)/2):
        u=sign*amp*(1-i)
        beta=simple(s.im(u**-2))
        c=u*beta*(1/(1-u*u)+i/(1+u*u))
        eu=simple(2*s.re(c))
        value=4*beta*sign*amp*(1-2*amp**2)/(1+4*amp**4)
        assert simple(P.subs({a:u,b:i}))==0
        assert simple(eu-value)==0 and eu!=0

for sign in (-1,1):
    u=sign*(1+i)/s.sqrt(2)
    def ev(f):
        return simple(f.subs({a:u,b:i}))
    assert ev(P)==0 and ev(s.diff(P,a))!=0
    deriv=simple(-ev(s.diff(P,b))/ev(s.diff(P,a)))
    beta=simple(s.im(u**-2)); assert beta==-1
    u_eta=simple(i*deriv)
    w1_eta=simple(-2*u_eta/u**3)
    w3_eta=2
    b2_eta=s.im(w3_eta*s.conjugate(u**-2)-s.conjugate(w1_eta))
    b3_eta=s.im(w1_eta)
    f1=1/(1-u*u); f2=i/(-1-u*u)
    f1_eta=2*u*u_eta/(1-u*u)**2
    f2_eta=(i*(-1-u*u)-i*(-2-2*u*u_eta))/(-1-u*u)**2
    C_eta=u_eta*beta*(f1-f2)+u*(b2_eta*f1+beta*f1_eta-b3_eta*f2-beta*f2_eta)
    mixed=simple(2*s.re(C_eta)+beta**2/2)
    assert mixed==s.Rational(1,2)+sign*s.sqrt(2) and mixed!=0
print("four transverse and two quadratic zero-weight contacts verified")
