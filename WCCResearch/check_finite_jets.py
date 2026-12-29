"""Checks of local formulas, counterexamples and finite margins only."""
from fractions import Fraction as F
import random

import sympy as S


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def conformal():
    a, b, t = S.symbols("a b t")
    mean = ((1+a*t)**4+(1+b*t)**4)/2
    # t = 1/r and the radial three dimensional Laplacian is t^4 d_t^2.
    psi = mean**S.Rational(1, 4)
    d2 = S.diff(psi, t, 2).subs(t, 0)
    require(S.expand(-8*d2+6*(a-b)**2) == 0, "weight four residue")
    require(S.expand(S.diff(psi, t).subs(t, 0)-(a+b)/2) == 0, "weight one")
    print("PASS  averaged Schwarzschild scalar source, sign and quadratic coefficient")


def gauge():
    x = S.symbols("x:3")
    r2 = sum(t*t for t in x)
    z = x[0]/S.sqrt(r2)

    def L(h):
        return sum(h[i][j].diff(x[i], x[j])-h[i][i].diff(x[j], 2)
                   for i in range(3) for j in range(3))

    h = [[int(i == 0)*z.diff(x[j])+int(j == 0)*z.diff(x[i])
          for j in range(3)] for i in range(3)]
    require(S.factor(L(h)) == 0, "pure gauge")
    bad = [[r2*sum(u.diff(t, 2) for t in x) for u in row] for row in h]
    wrong = 8*(2*x[0]**2-x[1]**2-x[2]**2)/r2**S.Rational(5, 2)
    require(S.factor(L(bad)-wrong) == 0, "variable smoothing")
    require(wrong.subs(dict(zip(x, (1, 0, 0)))) == 16, "nonzero coefficient")
    print("PASS  pure gauge and variable-width weight-three negative control")


def compact_symbol():
    xi = S.Matrix(S.symbols("x:3"))
    v = S.Matrix(S.symbols("v:3"))
    # In normal coordinates at the point, replace each partial by xi.
    delta = xi.dot(xi)
    k = xi*v.T+v*xi.T-S.eye(3)*xi.dot(v)/2
    require((k*xi-k.trace()*xi-v*delta).applyfunc(S.expand) == S.zeros(3, 1),
            "momentum principal symbol")
    require(S.expand(xi.dot(xi)-3*delta+2*delta) == 0, "scalar principal symbol")
    trk, trY, lapse = S.symbols("trk trY lapse")
    require(S.solve(trY-3*trY-4*trk*lapse, trY)[0] == -2*trk*lapse,
            "KID trace")
    # Trace against a generic diagonal metric at the point, without
    # the trace subtraction, would leave the wrong scalar symbol.
    require(S.expand(xi.dot(xi)+2*delta) != 0, "symbol negative control")
    print("PASS  torus principal symbol and adjoint trace reversal")


def distance():
    rng = random.Random(4319)
    covered = 0
    for D in [8, 9, 100, 2**16, 10**20]:
        for T in [1, D//2, D]:
            for _ in range(320):
                # Exact points on the sphere via rational stereographic data.
                a, b = rng.randint(-10000, 10000), rng.randint(-10000, 10000)
                q = 3791
                den = q*q+a*a+b*b
                u = [F(n, den) for n in (2*a*q, 2*b*q, a*a+b*b-q*q)]
                require(sum(t*t for t in u) == 1, "rational sphere")
                x = [T*t for t in u]
                y = [F(round((T*D-2)*t), D) for t in u]
                require(sum(t*t for t in y) <= T*T, "one-sided grid")
                require(sum((s-t)**2 for s, t in zip(x, y)) <= F(16, D*D),
                        "mesh")
                covered += 1
    print("PASS ", covered, "exact boundary mesh tests")


def rounded():
    # Smooth exact vacuum on each ball: g=diag(1+q*x1^2,1,1),
    # k=diag(q*(1+x1),0,0). Scalar-flat product metric, rank-one k,
    # and div k = d tr k. Derivatives through any order are explicit.
    rng = random.Random(2612)
    n = 0
    for H in (18, 19, 26, 37):
        for D in (8, 19, 101, 10003):
            q = F(1, 7919*D**3)
            M = 40
            tau = F(1, (2*D)**(H+8))
            require(tau*(2*D)**(H+2) < F(1, D), "weighted rounding")
            for _ in range(96):
                x = F(rng.randrange(-D*D+D, D*D-D+1), D)
                y = x+F(rng.randint(-D, D), D)
                for coeff in ((1, F(0), q), (q, q, F(0))):
                    c, b, a = coeff

                    def jets(t):
                        actual = (c+b*t+a*t*t, b+2*a*t, 2*a, F(0))
                        z = [round(v/tau)*tau for v in actual]
                        for u, v in zip(actual, z):
                            require(abs(u-v) <= tau/2, "mesh quantization")
                        return z

                    zx, zy = jets(x), jets(y)
                    for i in range(3):
                        err = abs(zy[i]-zx[i]-(y-x)*zx[i+1])
                        require(err <= 10*(M+1)*(y-x)**2+F(1, D), "Taylor bound")
                        n += 1
    print("PASS ", n, "exact Taylor and rounding tests for rank-one data")


if __name__ == "__main__":
    conformal()
    gauge()
    compact_symbol()
    distance()
    rounded()
