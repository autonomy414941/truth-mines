"""Checks for retime.tex. Run with python -W error."""
from fractions import Fraction as F
from math import sqrt
import numpy as np
import sympy as sp


def symbolic():
    # A past timelike or null T has g(T,T) = -r^2.
    E, r, theta, a, d, lam = sp.symbols("E r theta a d lam", positive=True)
    def speed(f):
        return 1 - 2*lam*f*E + (lam*f*r)**2
    assert sp.simplify(speed(theta/(2*E)) - 1 + lam*theta
                       - (lam*r*theta/(2*E))**2) == 0
    assert sp.simplify(speed(-theta*a*E/(2*d)) - 1 - lam*theta*a*E**2/d
                       - (lam*r*theta*a*E/(2*d))**2) == 0
    z, s = sp.symbols("z s", positive=True)
    gap = sp.sqrt(1-theta) + sp.sqrt(z*z + theta*s) - 1-z
    assert sp.simplify(gap.diff(theta).subs(theta, 0) - (s/z-1)/2) == 0
    # The sign of the proper-time derivative matters.
    opposite = sp.expand((1 + theta/(2*E)*E)**2)
    assert opposite != 1 - theta + theta**2/4
    # Critical flat model, with periodic rapidity.
    J = sp.Matrix([[1/r, 0], [-1/r**2, 1]])
    m = sp.simplify(J.T*sp.diag(-1, r**2)*J)
    assert m == sp.Matrix([[0, -1], [-1, r**2]])
    assert m.det() == -1
    print("Both deformations, first variation, critical smooth model OK")


def interval_trials():
    rng = np.random.default_rng(8627)
    worst = np.inf
    for _ in range(4000):
        n = 32
        s = np.exp(rng.uniform(-6, 3, (2,n)))
        e = np.exp(rng.uniform(-7, 7, (2,n)))
        r = e*rng.uniform(0, 1, (2,n))
        theta = rng.uniform(1.e-4, .99)
        mass = (e*s).sum(axis=1)
        length = s.sum(axis=1)
        b = (s[0]/e[0]).sum()
        f = np.array([theta/(2*e[0]), -theta*b*e[1]/(2*mass[1])])
        df = f*s
        assert abs(df.sum()) < 2.e-14*b
        assert np.cumsum(df.flat).min() >= -2.e-14*b
        for lam in [.02, .5, 1.]:
            sq = 1-2*lam*f*e + (lam*r*f)**2
            assert sq.min() >= 1-lam*theta-1.e-12
            actual = np.sum(s*np.sqrt(sq))
            lower = (sqrt(1-lam*theta)*length[0] +
                     sqrt(length[1]**2 + lam*theta*mass[1]/mass[0]*length[0]**2))
            assert actual >= lower*(1-5.e-14)
            worst = min(worst, actual/lower)
    print("4000 pairs of piecewise segments, three homotopy levels, min ratio", worst)
    for m, ratio in [(1.5, 2.), (2**(-1.08), .5)]:
        theta = .01
        excess = (sqrt(1-theta)+sqrt(m*m+theta*ratio))/(1+m)-1
        assert excess > .00004
        print("relative gap for", ratio, m, excess)


def exponents():
    # Exact comparisons, including near a flat Kasner tuple.
    for u in map(F, [1,2,10,100,10000,100000000]):
        p = [v/(1+u+u*u) for v in [-u, 1+u, u*(u+1)]]
        assert sum(p) == sum(x*x for x in p) == 1
        eps = (1-max(p))/(2*(1+max(p)))
        assert 2 > (1+eps)*(1+max(p))
    for n in [1,2,3,8]:
        for q in [F(1,10000), F(1,2), F(1), F(1729)]:
            assert (1+(n+1)*q > 1+2*q) == (n > 1)
    print("Exact vacuum Kasner and conformal collapse tests passed")


if __name__ == "__main__":
    symbolic()
    interval_trials()
    exponents()
