"""Distance, focusing, gap, and singular upper-limit checks. No field solver."""
from fractions import Fraction as F
from math import cosh, sinh, exp, pi, sqrt
from itertools import product

import mpmath as mp
import sympy as sp


def flat_polar():
    # y=(A,0), slice t=0. The spatial label is r=A tanh(omega).
    # The initial polar density and the boosted area density must agree.
    A, t, r, omega = sp.symbols("A t r omega", positive=True)
    u = sp.sqrt((A-t)**2-r**2)
    assert sp.simplify(sp.diff(u,t)**2-sp.diff(u,r)**2-1) == 0
    assert sp.simplify(-sp.diff(u,t)-(A-t)/u) == 0
    radius = A*sp.sinh(omega)/sp.cosh(omega)
    length = A/sp.cosh(omega)
    assert sp.trigsimp(sp.diff(radius, omega)*radius**2*sp.cosh(omega)
                       - length**3*sp.sinh(omega)**2) == 0
    # At slice time t the flow shrinks this radius by 1-t/A.
    assert sp.simplify(((A-t)**2-(radius*(1-t/A))**2)
                       - (length*(1-t/A))**2).trigsimp() == 0

    count = 0
    for a, cutoff, A0, k in product(range(2, 10), range(1, 6), range(12, 28), range(1, 11)):
        if a+cutoff >= A0:
            continue
        l = F(a+cutoff) + F(A0-a-cutoff)*F(k,11)
        T = F(cutoff)
        for t0 in (T, T/2, T/7):
            boost = F(A0)/l
            r0 = t0/boost
            ratio = (1-r0/l)**3
            assert boost >= 1 and 0 < r0 <= t0 and l-r0 > a
            assert ratio >= (a/(a+T))**3
            assert ratio == (1-t0/A0)**3
            count += 1
    return count+4


def milne():
    # Unit hyperboloid in the future cone with flat spacetime curvature.
    # The normal beam has J(t)=(1+t)^3, theta=3, the cone is Cauchy here.
    # For y=(R,0) and label chi:
    # u^2=R^2+1-2R cosh chi, nu=(R cosh chi-1)/u.
    R, x, b = sp.symbols("R x b", positive=True)
    u2 = R**2 + b**2 - 2*b*R*sp.cosh(x)
    assert sp.trigsimp((R*sp.cosh(x)-b)**2-R**2*sp.sinh(x)**2-u2) == 0
    assert sp.trigsimp(sp.diff(u2,b)**2-sp.diff(u2,x)**2/b**2-4*u2) == 0
    # On chi=X the area is 4pi sinh^2 X. Volume is pi(sinh(2X)-2X).
    # A strict area test survives even when the numerical trace test fails.
    assert sp.trigsimp(sp.diff(sp.sinh(2*x)-2*x,x)-4*sp.sinh(x)**2) == 0
    failure = 0
    count = 3
    for k in range(1, 91):
        X = k/10
        V = pi*(sinh(2*X)-2*X)
        area = 4*pi*sinh(X)**2
        assert area > 2*V
        if 27*V > 4*(4*pi/(9*sqrt(3))*(36*pi)**(1/3))**3:
            failure += 1
        for R0 in (1.05*exp(X), 2*exp(X), 10*exp(X)):
            m = sqrt(R0*R0+1-2*R0*cosh(X))
            excess = R0-1-m
            assert cosh(X)-1 < excess < exp(X)-1
            assert (R0*cosh(X)-1)/m > 1
            count += 2
    assert failure > 50
    return count+91


def constants():
    mp.mp.dps = 60
    c = 4*mp.pi/(9*mp.sqrt(3))
    C = 13*72*mp.sqrt(6)*c**(-mp.mpf("1.5"))
    assert C < 5000
    for eps in [mp.mpf(1)/k for k in (1, 2, 10, 100, 1000, 100000)]:
        R = mp.sqrt(6/(c*eps))
        miss = mp.quad(lambda t:(1+t**mp.mpf("1.5"))**(-2),[R, mp.inf])
        assert 0 < miss < c*eps/12
        for I in [mp.mpf(1)/240, 1, mp.mpf("4.83")]:
            delta = eps/48
            xi = 2*I*c/3
            M = 4*(c*I)**3*(1-eps)
            L = R/(xi*delta)
            assert mp.almosteq(xi+M/(27*xi*xi), I*c*(1-eps/3))
            assert (1-delta)/(1+delta)**3*(c-miss) >= c*(1-eps/6)
            assert L*(1+12/eps) < 5000/(I*eps**mp.mpf("2.5"))
    n = 0
    for k in range(1,1201):
        e = F(k,1200)
        d = e/48
        beta = (1-d)/(1+d)**3*(1-e/12)
        assert beta > 1-e/6
        assert (1-e/3) / beta < (1-e/12)**2
        n += 2
    print("Explicit coefficient before rounding", mp.nstr(C,15))
    return 61+n


def finite_end():
    # A concentration cut before an incomplete endpoint may carry full mass.
    # On [0,1), u_i decreases across a final layer of width 1/i.
    # On compact prefixes its large negative derivative is never seen.
    n = 0
    for i in (3,17,71,251):
        for a in (F(0),F(1,2),F(9)):
            hi = (1+a)**3
            lo = (1+a*(1-F(1,i)))**3
            avg = F(1) if a == 0 else i*((1+a)**4-(1+a*(1-F(1,i)))**4)/(4*a)
            assert 1 <= lo <= avg <= hi
            assert hi-avg <= 3*a*(1+a)**2/i
            n += 2
        # Focal Jacobian (1-t)^3 suppresses the concentration.
        assert F(1,4*i**3) < F(1,i**3)
        n += 1
    # Recovering durations in mean from one-sided convergence.
    for k in range(2,101):
        start = [F(i,k) for i in range(k)]
        later = [min(F(1),max(F(0),v+F((-1)**j,k))) for j,v in enumerate(start)]
        neg = sum(max(x-y,0) for x,y in zip(start,later))
        norm = sum(abs(x-y) for x,y in zip(start,later))
        assert norm == sum(later)-sum(start)+2*neg
        n += 1
    return n


if __name__ == "__main__":
    cases = [flat_polar(),milne(),constants(),finite_end()]
    print("Passed",sum(cases),"polar, hyperboloid, iteration and end tests",cases)
