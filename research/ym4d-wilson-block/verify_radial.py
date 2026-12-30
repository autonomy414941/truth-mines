"""Exact checks for the two elementary plaquette theorem.

The finite transforms use b = 4 log(2) or 5 log(2) so the relevant
exponentials are rational. No numerical model is used as a premise.
"""
from fractions import Fraction as F
from itertools import product


def check(p, detail="radial check failed"):
    if not p:
        raise ArithmeticError(detail)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def coefficients():
    # The inner ball has half the larger radius in dimension four.
    third = F(1, 3)
    check((third/(2*third))**4 == F(1, 16))
    check(third+2*third == 1 and third+third == 2*third)
    # (b+9)^2 - 3(b+9)/r - b^2, worst at r=1/3.
    check(18-3/third == 9 and 81-27/third == 0)
    check(9*(1-third) == 6)
    check(32*3**6 < 2**15)
    check(F(1, 5*20)-F(4, 2*20**2) == F(1, 200))
    # exp(t)>=1+t gives 1-exp(-1/200)>=1/201.
    check(F(1, 201) > F(1, 400) > F(1, 2**9))
    check(15+9 == 24 and 24+5+15 == 44)
    check(F(24*17**2, 16**2) < 32)
    print("inner-ball, radial barrier, Taylor and two-link margins passed")


def units():
    return ([tuple(F(s if i == j else 0) for j in range(4))
             for i in range(4) for s in (-1, 1)]
            + [tuple(F(t, 2) for t in a) for a in product((-1, 1), repeat=4)])


def weight(u, x, m):
    v = m*dot(u, x)
    check(v.denominator == 1)
    return F(2)**int(v)


def radial(u, x, m, mass, obs, direction):
    w = [p*weight(g, x, m) for g, p in zip(u, mass, strict=True)]
    t = [dot(g, direction) for g in u]
    z = sum(w)
    dz = dot(w, t)
    n = dot(w, obs)
    dn = sum(a*b*c for a, b, c in zip(w, t, obs, strict=True))
    derivative = (dn*z-n*dz)/(z*z)
    # Independent centered covariance under the tilted measure.
    cov = sum(a*(b-dz/z)*(c-n/z)
              for a, b, c in zip(w, t, obs, strict=True))/z
    check(derivative == cov, "quotient / covariance identity")
    logder = None
    if n and min(obs) > 0:
        logder = dn/n-dz/z
        check(logder == derivative/(n/z), "log quotient identity")
    return n/z, derivative, logder


def transforms():
    u = units()
    check(len(set(u)) == 24 and all(dot(g, g) == 1 for g in u))
    m = 4
    check(all(sum((a*a for a in g)) == 1 for g in u),
          "Laplacian eigenvalue must be b^2")
    count = 0
    for j in range(1, 17):
        mass = [F(1+(j*i+2*i*i) % 29) for i in range(len(u))]
        signed = [F(((i+1)**2+7*j*i+j) % 21 - 10, 10)
                  for i in range(len(u))]
        for f in (signed, [2+s for s in signed]):
            rows = [radial(u, x, m, mass, f, x) for x in u]
            vals, derivatives, logders = zip(*rows, strict=True)
            ratio = min(vals)/max(vals) if min(vals) > 0 else None
            osc = max(vals)-min(vals)
            check(osc > 0)
            check(max(map(abs, derivatives)) >= osc/F(2**(15+2*m)))
            if min(f) > 0:
                check(max(map(abs, logders)) >= (1-ratio)/F(2**(15+2*m)))
            count += len(rows)
    # A nonunit source would spoil the common Laplacian eigenvalue.
    short = (F(1, 2), F(1, 2), F(1, 2), F(0))
    check(dot(short, short) != 1)
    print(count, "exact finite-direction tests of the two transform identities passed")


def tangent_control():
    x = (F(1), F(0), F(0), F(0))
    v = (F(0), F(1), F(0), F(0))
    y = (F(3, 5), F(4, 5), F(0), F(0))
    u = [v, tuple(-a for a in v)]
    check(dot(x, v) == 0 and dot(y, y) == 1)
    pos = (F(1), F(1))
    signed = (F(1), F(-1))
    check(radial(u, x, 5, pos, signed, v)[1] == 1)
    check(radial(u, x, 5, pos, signed, x)[1] == 0)
    check(radial(u, y, 5, pos, signed, y)[1] == F(4, 5)*F(4*256, 257**2))
    alternative = (F(3), F(1))
    check(radial(u, x, 5, pos, alternative, x)[2] == 0)
    check(radial(u, y, 5, pos, alternative, y)[2] > 0)
    print("zero initial radial response, nonzero tangent and rotated responses passed")


if __name__ == "__main__":
    coefficients()
    transforms()
    tangent_control()
