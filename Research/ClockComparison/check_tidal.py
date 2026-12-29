"""Independent tests for tidal.tex. Python 3, NumPy, SciPy, SymPy."""
from fractions import Fraction as Q
import math
import random

import numpy as np
from scipy.integrate import solve_ivp
import sympy as s


def sky_moment(indices, n):
    if any(x % 2 for x in indices):
        return Q(0)
    num = math.prod(math.prod(range(1, k, 2)) for k in indices)
    den = math.prod(range(n, n+sum(indices), 2))
    return Q(num, den)


def cancellation():
    # At a fixed pole q=0, drop s=1. h_{ab} = b_{ab} (l.x)^j.
    # Rotate l so that only its first spatial component is nonzero.
    # Azimuthal averaging then kills off-diagonal spatial terms
    # and mixed temporal terms other than 01.
    x = s.Symbol('x')
    for n in (2, 3, 4, 6):
        m = n-1

        def mean(poly):
            return sum(c*sky_moment([k], n)
                       for (k,), c in s.Poly(poly, x).terms())

        assert mean(x**2) == Q(1, n)
        for t, z in [(0, 1), (3, -2), (1, 1), (-2, 0)]:
            lV = -t + z*x
            for a, b, c, d in [(1, 0, 0, 0), (0, 1, 0, 0),
                               (0, 0, 1, 0), (0, 0, 0, 1)]:
                # b00=a, b01=b, b11=c, bii=d for i>=2.
                tr_sp = c+m*d
                tr = -a+tr_sp
                bww = c*x*x + d*(1-x*x)
                bVV = a-2*b*x+bww
                b0V = -a + b*x
                blV = -t*b0V + z*(-b+c*x)
                for j in (0, 1, 2, 3, 4, 7, 11):
                    # P and B omit common input measure variation.
                    P = -Q(m*a, 2) if j == 0 else 0
                    if j > 0:
                        G = b0V*lV - Q(t, 2)*bVV
                        P += Q(m, j+1)*lV**(j-1)*G
                    B = lV**j*((tr_sp-bww)/2 - Q(m, 2*(j+1))*bVV)
                    Ric = 0
                    if j > 1:
                        Ric = Q(j-1, j+1)*lV**(j-2)*(
                            blV*lV - Q(z*z-t*t, 2)*bVV - tr*lV*lV/2)
                    assert mean(P-B-Ric) == 0, (n, j, t, z, a, b, c, d)
        print("integrated linearized Ricci identity, spatial dimension", n)


def optics():
    # Noncommuting trace-free tidal matrices in rotating frames.
    for m in (2, 3):
        for scale in (0.15, 1.4, 3.5):
            def T(t):
                M = np.diag([math.cos(t*5), -math.cos(t*5)]+[0]*(m-2))
                M[0, 1] = M[1, 0] = math.sin(t*5)
                if m > 2:
                    M[0, 2] = M[2, 0] = 0.7*math.cos(7*t)
                return scale*M

            def differential(u, F):
                Y, Z = F[:2*m*m].reshape(2, m, m)
                if u == 0:
                    d = 0.
                else:
                    U = Z@np.linalg.inv(Y)
                    shear = U-np.eye(m)*np.trace(U)/m
                    d = (1-u)*np.linalg.det(Y)**(1/m)*np.sum(shear**2)/m
                return np.r_[Z.ravel(), (-T(u)@Y).ravel(), d]

            init = np.r_[np.zeros(m*m), np.eye(m).ravel(), 0.]
            sol = solve_ivp(differential, [0, 1], init, method="DOP853",
                            rtol=2e-12, atol=2e-14)
            assert sol.success
            jac = np.linalg.det(sol.y[:m*m, -1].reshape(m, m))
            assert 0 < jac < 1
            discrepancy = abs(1-jac**(1/m)-sol.y[-1, -1])
            assert discrepancy < 3e-11
            print("screen", m, "amplitude", scale, "area loss",
                  f"{1-jac:.7g}", "error", f"{discrepancy:.2g}")


def overlaps():
    rng = random.Random(317)
    for N in (6, 24, 180, 320, 900):
        energies = np.array([rng.random()/(1+j)**1.1 for j in range(N)])
        roots = np.sqrt(energies)
        constants = [1.]
        for j in range(N-1):
            constants.append(constants[-1]+2**(j/2)*(roots[j]+roots[j+1]))
        weights = 2.**(-np.arange(N))
        lhs = weights@(np.array(constants)**2)
        bound = ((1+math.sqrt(2*sum(energies)))/(1-2**(-0.5)))**2
        assert lhs <= bound
    print("dyadic primitive constants controlled on 900 intervals")


def rosen():
    u = s.Symbol("u", positive=True)
    h = s.Function("H")(u)
    a = s.Function("a")(u)
    pieces = []
    for sig in (1, -1):
        r = a*s.exp(sig*h)
        val = (r.diff(u, 2)/r).subs(a.diff(u, 2), -a*h.diff(u)**2)
        assert s.simplify(val - sig*(h.diff(u, 2)
                                    +2*a.diff(u)*h.diff(u)/a)) == 0
        pieces.append(val)
    assert s.simplify(sum(pieces)) == 0
    z, p = s.symbols("z p", positive=True)
    # u = exp(-z). For p>2 the exponent is strictly positive.
    assert s.simplify((s.exp(z/2)/z)**p*s.exp(-z)
                      -s.exp((p/2-1)*z)/z**p) == 0
    print("vacuum Rosen powers and exact primitive threshold checked")


if __name__ == "__main__":
    cancellation()
    optics()
    overlaps()
    rosen()
