"""Finite checks of moving-pole formulas in cuts.tex. No PDE solver required."""
import itertools
from fractions import Fraction
import math
import random

import numpy as np
from scipy.special import roots_jacobi
import sympy as sp


def change_of_coordinates():
    # X=C(t)y+w(t), T=tau(t) in Minkowski space. Check g(k,P)=A h
    # and the volume coefficient by exact rational linear algebra.
    rng = random.Random(313)
    for n in (2, 3, 4, 5):
        for j in range(18):
            C = sp.eye(n)
            for i in range(n):
                C[i, i] = sp.Rational(i+1, 2)
                for k in range(i):
                    C[i, k] = sp.Rational(rng.randrange(-5, 6), 4)
            B = C.inv()*sp.Matrix([sp.Rational(rng.randrange(-2, 3), 15)
                                   for _ in range(n)])
            a = C.T*C
            A = C.det()
            N = sp.Rational(j+4, 3)
            directions = []
            for _ in range(2):
                raw = sp.Matrix([rng.randrange(-3, 4) for _ in range(n-1)])
                r2 = raw.dot(raw)
                directions.append(sp.Matrix([1-r2, *(2*raw)])/(1+r2))
            ray, slope = directions
            g = sp.zeros(n+1)
            g[0, 0] = B.dot(a*B)-N*N
            g[1:, 1:] = a
            g[1:, 0] = a*B
            g[0, 1:] = B.T*a
            assert g.det() == -(A*N)**2
            k = sp.Matrix([-1/N, *(B/N+C.inv()*ray)])
            assert k.dot(g*k) == 0
            u = C.T*slope
            p = u/(N-u.dot(B))
            l = sp.Matrix([1, *(-p)])
            P = -A*N*g.inv()*l
            assert P.dot(l) == 0
            h = 1+p.dot(B+N*C.inv()*ray)
            assert k.dot(g*P) == A*h
            assert P[0]*N**(n+1) == A*N**n*(1+p.dot(B))
            assert g[0, 0] < 0 and h >= 0
    print("72 rational ADM graph variations, null slope and lapse coefficients")


def rindler():
    # Past affine length from pole rho=R in Rindler coordinates is R*S/D.
    # D=cosh(s)-mu*sinh(s) is the changing normal energy.
    # Use both graphs t=+-log(rho), and rays approaching tangency.
    r, m, u = sp.symbols('r m u', positive=True)
    c, s = (u+1/u)/2, (u-1/u)/2
    D = c-m*s
    aff = r*s/D
    speed = u*sp.diff(aff, u)
    assert sp.cancel(speed-r/D**2) == 0
    mu1 = (m*c-s)/D
    assert sp.cancel(sp.diff(mu1, m)-1/D**2) == 0
    for sign in (-1, 1):
        t1 = sign*sp.log(r)-sp.log(u)
        rho1 = r/D
        # Jacobian in t,rho,mu. Transverse position and azimuth add
        # a unit triangular block. For n=3 the sky density is dmu dphi.
        J = sp.Matrix([t1, rho1, mu1]).jacobian([r, u, m]).det()*u
        assert sp.cancel(J-(1+sign*m)/D**3) == 0
    print("Rindler null flux on both graphs and the affine speed")

    # Spatial lower section is a ball of radius R*S, centre R*C.
    # Weighted by lapse its volume is vol(B_n)*R^(n+1)*C*S^n.
    # Test its translated time derivative and radial derivative
    # against the killed-cone variation, normalized by sphere area.
    err = 0
    for n in (2, 3, 4, 6):
        alpha = (n-3)/2
        mu, wt = roots_jacobi(256, alpha, alpha)
        wt /= np.sum(wt)
        for t in (0.02, 0.4, 0.75, 1.1, 1.5, 2):
            C, S = math.cosh(t), math.sinh(t)
            D = C-mu*S
            time = wt @ (D**(-n-1))
            radial = wt @ (mu*D**(-n-1))
            err = max(err, abs(time/(C*C+S*S/n)-1),
                      abs(radial/((1+1/n)*C*S)-1))
    assert err < 2e-9, err
    print("Rindler variation at 24 finite drops, relative error", err)


def exponent():
    # Check the Young/Jensen inequality with pathological speeds.
    pools = [Fraction(1, 50), Fraction(1, 7), Fraction(3), Fraction(625)]
    for n in (2, 3, 4, 6):
        for raw in itertools.product(pools, repeat=5):
            avg = sum(raw)/len(raw)
            power = sum(x**n for x in raw)/len(raw)
            assert n*avg**(n-1)*raw[-1] <= (n-1)*power+raw[-1]**n
    print("4096 exact affine average estimates")


if __name__ == '__main__':
    change_of_coordinates()
    rindler()
    exponent()
