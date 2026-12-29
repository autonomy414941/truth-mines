"""Exact and high-precision model tests for horizon-slope and horizon-budget."""
from fractions import Fraction as F
from itertools import product
import mpmath as mp
import sympy as sp


def double_cut():
    x, z = sp.symbols("x z", positive=True)
    f = -sp.log(1-x*x)
    nu = (1+x*x)/(1-x*x)
    v = 2*x/(1+x*x)
    assert sp.factor(nu**2-1-sp.diff(f,x)**2) == 0
    assert sp.factor(v*nu-sp.diff(f,x)) == 0
    assert sp.factor(sp.diff(v,x)-2*(1-x*x)/(1+x*x)**2) == 0
    # Distributional derivative on a circle minus a point.
    assert sp.integrate(sp.diff(v,x), (x, -1, 1)) == 2
    for k in range(11):
        phi = x**k
        assert sp.simplify(sp.diff(phi*v,x)-phi*sp.diff(v,x)-v*sp.diff(phi,x)) == 0
        assert (phi*v).subs(x,1) - (phi*v).subs(x,-1) == 1+(-1)**k
    height = -sp.log(1-z*z)
    mass = -2*z+2*sp.log((1+z)/(1-z))
    assert sp.factor(sp.diff(mass,z)-2*nu.subs(x,z)) == 0
    assert sp.factor(sp.diff(height,z)*2*v.subs(x,z) -
                     2*((sp.diff(f,x)**2/nu).subs(x,z))) == 0
    mp.mp.dps = 70
    for k in range(1, 31):
        s = mp.mpf(2*k)
        a = mp.sqrt(1-mp.exp(-s))
        n = -2*a+2*mp.log((1+a)/(1-a))
        # Exact remainder bound in the finite part at the missing point.
        assert abs(n-2*s-4*mp.log(2)+2) <= 4*mp.exp(-s)
    return 11+30+6


def holder():
    # u=a/alpha, v=sqrt(alpha*t), tested with rational arguments.
    # Defect (1+u^3)(1+v^3)^2 - (1+u*v^2)^3 vanishes exactly at u=v.
    u, v = sp.symbols("u v")
    d = (1+u**3)*(1+v**3)**2 - (1+u*v**2)**3
    quotient, remainder = sp.div(sp.expand(d), (u-v)**2, u)
    assert remainder == 0
    assert all(c > 0 for c in sp.Poly(quotient,u,v).coeffs())
    count = 0
    entries = sorted({F(j, k) for k in range(1, 12) for j in range(30)})
    for a, b in product(entries, repeat=2):
        defect = (1+a**3)*(1+b**3)**2 - (1+a*b**2)**3
        assert defect >= 0 and ((defect == 0) == (a == b))
        count += 1
    return count


def moments():
    mp.mp.dps = 60
    c3 = 4*mp.pi/(9*mp.sqrt(3))
    one = mp.mpf(1)
    for n in range(2, 8):
        q = mp.mpf(n)/(n-1)
        integ = lambda f: mp.quad(f, [0,1,mp.inf])
        c = integ(lambda t:(1+t**q)**(1-n))
        volume = integ(lambda t:(1+t**q)**(-n))
        moment = n**n*integ(lambda t: t**q*(1+t**q)**(-n))
        assert mp.almosteq(volume, (n-1)*c/n, rel_eps=mp.mpf("1e-48"))
        assert mp.almosteq(moment, n**(n-1)*c, rel_eps=mp.mpf("1e-48"))
        factor = (n-1)**((n-1)*one/n)*c
        assert mp.almosteq(moment**(one/n)*volume**((n-1)*one/n), factor, rel_eps=mp.mpf("1e-48"))
        if n == 3:
            assert abs(c-c3) < mp.mpf("1e-48")
    c = 2**(mp.mpf(2)/3)*c3
    print("Dimension three trace coefficient", mp.nstr(c,30))
    return 19


def ray_profiles():
    t = sp.symbols("t", positive=True)
    # Screen expansion trace and eigenvalues. y=t^p and j=y^2.
    count = 0
    for k in range(1,33):
        p = sp.Rational(k,32)
        theta = 2*p/t
        sigma = sp.sqrt(p*(1-p))/t
        plus, minus = p/t+sigma, p/t-sigma
        assert sp.simplify(sp.diff(theta,t)+plus**2+minus**2) == 0
        assert sp.simplify(sp.diff(t**p,t,2)+sigma**2*t**p) == 0
        # The log shear integrand is 2p(1-p)/t.
        assert sp.simplify(t*((plus-theta/2)**2+(minus-theta/2)**2)-2*p*(1-p)/t)==0
        count += 3
    # For quadratic growth with tau=t*(log t)^b, compare both clock tests.
    for k in range(1, 17):
        b = sp.Rational(k,8)
        tau = t*sp.log(t)**b
        loss = t**2*sp.diff(tau,t)/tau**3
        assert sp.simplify(loss/(t/tau**2)-1-b/sp.log(t)) == 0
        assert (2*k > 8) == (float(b) > .5)
        count += 2
    # An affine-incomplete end can have positive area and finite L2 shape.
    # This is a scalar check of the index implication only.
    for k in range(1,31):
        a = F(k,11)
        for s in (F(1,30), F(1,3), F(1,2), F(29,30)):
            grow = 2*a/(1+a*s)
            collapse = -2/(1-s)
            assert grow > 0 > collapse
            assert -2*a*a/(1+a*s)**2 == -grow**2/2
            assert -2/(1-s)**2 == -collapse**2/2
            count += 3
    return count


if __name__ == "__main__":
    checks = [double_cut(),holder(),moments(),ray_profiles()]
    print("Passed", sum(checks), "cut, weight, moment and ray profile cases", checks)
