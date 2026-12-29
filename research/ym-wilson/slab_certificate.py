"""Rational upper iteration for the one-site slab calculation.

Each sweep is simultaneous, including the two error functionals taken
from the old rows. All printed decimal bounds are rounded upward.
Only the Python standard library is needed.
"""

from fractions import Fraction as F
from math import isqrt


def upper(value):
    unit = 10**8
    return F(-(-value.numerator * unit // value.denominator), unit)


def integers(n=40_000, depth=12, sweeps=70, verbose=True):
    r, t = F(3, 10), F(3, 5)
    root = isqrt(n)
    end = depth + 1

    def j(k):
        return (k**3 - k) // 6

    def d(k):
        return F(k, n**2) + F(2, n)

    def a(k):
        return F(40 * (j(k) + k), n**2)

    def b(k):
        return F(40 * (j(k) + k), n * root)

    m = [F(1)] * (end + 2)
    y = m[:]
    z = m[:]
    for _ in range(sweeps):
        e = r*m[2] + d(1)*m[1] + a(1)
        h = r*y[2] + d(1)*y[1] + b(1)
        mm, yy, zz = m[:], y[:], z[:]
        mm[1] = min(m[1], upper(r + e))
        yy[1] = min(y[1], upper(r + h))
        mm[2] = min(m[2], upper(r*m[3] + F(39, 100)*r*r + r*e +
                                 e*m[1] + d(2)*m[2] + a(2)))
        zz[2] = min(z[2], upper(r*z[3] + r*r + r*h + (2*r + e)*e +
                                 d(2)*z[2] + b(2)))
        for k in range(2, end + 1):
            yy[k] = min(y[k], upper(r*y[k+1] + (r+e)*y[k-1] +
                        sum(y[i]*m[k-i] for i in range(1, k-1)) +
                        d(k)*y[k] + b(k)))
            if k == 2:
                continue
            mm[k] = min(m[k], upper(r*m[k+1] + (r+2*e)*m[k-1] +
                        sum(m[i]*m[k-i] for i in range(2, k-1)) +
                        d(k)*m[k] + a(k)))
            zz[k] = min(z[k], upper(r*z[k+1] + (r+e)*z[k-1] + m[1]*m[k-1] +
                        sum(z[i]*m[k-i] for i in range(2, k-1)) +
                        d(k)*z[k] + b(k)))
        m, y, z = mm, yy, zz

    e = r*m[2] + d(1)*m[1] + a(1)
    h = r*y[2] + d(1)*y[1] + b(1)
    q, q1 = F(1056, 1000), F(831, 1000)
    qsquare = 1 + r*r + 2*r*h
    if q*q < qsquare or q1*q1*2 < qsquare + z[2] + 2*r*z[3] + r*r:
        raise ArithmeticError("Gradient bounds failed")

    ell = [F(40*k) for k in range(end + 2)]
    for _ in range(sweeps):
        p = [F(0)]*(end + 1)
        for k in range(1, end + 1):
            p[k] = (d(k)*ell[k] + F(510*(j(k)+k), n) + t*m[k]*ell[1] +
                    (r+2*e)*ell[k-1] +
                    2*sum(m[i]*ell[k-i] for i in range(2, k)))
        out = ell[:]
        for k in range(1, depth + 1):
            out[k] = min(ell[k], upper((q1 if k == 1 else q) + p[k] +
                                        r*p[k+1] + r*r*ell[k+2]))
        ell = out
    if verbose:
        print(" N =", n, "   scaled integer upper bounds, denominator 10^8")
        print(" k          m          y          z             l")
        for i in range(1, depth + 3):
            print(f"{i:2}", *(f"{int(10**8*u[i]):10}" for u in (m, y, z)),
                  f"{int(10**8*ell[i]):13}")
        print("epsilon, epsilon prime", upper(e), upper(h))
        print("l1 <=", ell[1], "    6u*l1 <=", t*ell[1])
    if ell[1] >= F(8, 5):
        raise ArithmeticError("Contraction bound failed")
    return m, y, z, ell


def curvature():
    c, d, r = F(10, 9), F(17, 50), F(1, 10000)
    half = F(1, 2)
    w = 1 - c*(half-r)
    k0, k1 = F(3703, 10000), F(3705, 10000)
    vmax = c*c/2-k0+(c-c*c/2+2*k1)**2/(4*(c-c*c/8+k0))
    z0, z1, a = F(532, 1000), F(535, 1000), F(178, 1000)
    v = c*d+c*c/8
    checks = [w <= F(4446, 10000), k0 <= (1-c*half)*F(5, 6),
              w*F(5, 6) <= k1, z0 <= v,
              max(vmax, v)+c*c*d*d*r <= z1, c*(half-d*(1-r)) <= a,
              half-F(4446, 10000)*F(3, 5)-z1*F(9, 25)-a*a/(4*z0) > F(1, 40)]
    if not all(checks):
        raise ArithmeticError("Integrated curvature bound failed")
    print("Curvature bounds passed")


if __name__ == "__main__":
    curvature()
    integers()
