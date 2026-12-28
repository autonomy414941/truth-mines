"""Reference L(2,1), G5 = ell = 1. Formula numbers from Armas 2612.22142v1."""

from functools import lru_cache
from itertools import combinations
from math import isqrt

import sympy as S
from sympy import I, Matrix, prod, sqrt
from sympy import Rational as Q

h, Y, d, a = Q(1, 4), Q(1, 10), S.Integer(-14), Q(5, 8)
x = list(map(S.sympify, [-3, -1, h, 2]))
g = [prod(t - u for u in x if t != u) for t in x]
t = [(-1 if i < 2 else 1) * sqrt(abs(Y - u) * (u - d) ** 3) / g[i] for i, u in enumerate(x)]


def coeff(T):
    r, s, u, v = T
    return (
        Matrix([r + s + 2 * a * r, -a * (r + s) - 2 * s]),
        Matrix([a * (u - v) - 2 * v, v - u - 2 * a * u]),
        Matrix([a * (v - u) - 2 * u, u - v - 2 * a * v]),
        Matrix([r + s + 2 * a * s, -a * (r + s) - 2 * r]),
    )


f0, fb, fc, fp = coeff(t)
inv = -Matrix.hstack(fb, fc).inv()
b0, c0 = (inv * f0).applyfunc(S.radsimp)
b1, c1 = (inv * fp).applyfunc(S.radsimp)
A, B, C = b1 * c1, b0 * c1 + b1 * c0 - 1, b0 * c0
z = (-B - sqrt(B**2 - 4 * A * C)) / (2 * A)
b, c = b0 + b1 * z, c0 + c1 * z


def rod(T):
    f, l, m, p = coeff(T)
    return f + l * b + m * c + p * z


D1, D2 = rod([v / (d - u) for u, v in zip(x, t)])
Y1, Y2 = rod([-sqrt(806) / 5200 * v / (Y - u) for u, v in zip(x, t)])


def cubic(k):
    return -Y2 - 3 * k * D1 + 3 * k * k * D2 + k**3 * Y1


# S3.5 to S3.9. Use separate principal roots, including negative arguments.
G0, G1, G2, G3 = (
    1 + a * a * b * b * c * c,
    a * a + b * b * c * c,
    -b * b - a * a * c * c,
    -c * c - a * a * b * b,
)
H = (
    (Y - d)
    / 2
    * (
        G0 * (d + 1) ** 2
        - 3 * G1 * (h + 1) * (d + 3) ** 2 / (5 * (h + 3))
        + 2 * G2 * (h + 1) * (d - 2) ** 2 / (5 * (2 - h))
        - 6 * G3 * (d - h) ** 2 / ((2 - h) * (h + 3))
    )
)
sol = [None, a, I * b, I * c]
s = x[1]


def weight(m, e):
    if m == 0:
        point, scale = s, 1
    else:
        j, k = sorted({1, 2, 3} - {m})
        M = x[j] * x[k] - x[0] * x[m]
        N = x[0] * x[m] * (x[j] + x[k]) - x[j] * x[k] * (x[0] + x[m])
        P = x[j] + x[k] - x[0] - x[m]
        point = (M * s + N) / (P * s - M)
        scale = (P * s - M) ** 2 / (-M * M - N * P)
    return scale * sum((point - x[i]) ** 2 / g[i] for i in e)


K = 0
for i, j in combinations(range(4), 2):
    e = {i, j}
    other = set(range(4)) - e
    l, m = sorted({1, 2, 3} - {j} if i == 0 else e)
    aa = sol[j] if i == 0 else -sol[sum(other)]

    def q(y, E):
        return prod(sqrt(y - x[k]) for k in E)

    W = (
        weight(0, e)
        + sol[l] ** 2 * weight(l, e)
        + sol[m] ** 2 * weight(m, e)
        + sol[l] ** 2 * sol[m] ** 2 * weight(6 - l - m, e)
    )
    K -= aa * q(Y, e) * q(d, e) * q(d, other) ** 2 * W

# Certified rational bounds for real radical expressions, by interval arithmetic.

scale = 10**40


def mul(X, Y):
    parts = [p * q for p in X for q in Y]
    return min(parts), max(parts)


def root(r):
    assert r >= 0
    return Q(isqrt(int(r * scale**2)), scale)


variable_ranges = {}


@lru_cache(None)
def iv(e):
    if e in variable_ranges:
        return variable_ranges[e]
    if e.func == S.Abs:
        lo, hi = iv(e.args[0])
        return (S.Zero if lo <= 0 <= hi else min(abs(lo), abs(hi)), max(abs(lo), abs(hi)))
    if e.is_Rational:
        return e, e
    if e.is_Add:
        lo, hi = zip(*(iv(arg) for arg in e.args))
        return sum(lo), sum(hi)
    if e.is_Mul:
        v = (1, 1)
        for arg in e.args:
            v = mul(v, iv(arg))
        return v
    if e.is_Pow:
        base, ex = e.args
        lo, hi = iv(base)
        if ex.q == 2:
            lo, hi = root(lo), root(hi) + Q(1, scale)
        else:
            assert ex.q == 1
        if ex < 0:
            assert lo * hi > 0
            lo, hi = 1 / hi, 1 / lo
        v = (1, 1)
        for _ in range(abs(int(ex.p))):
            v = mul(v, (lo, hi))
        return v
    raise ValueError(e)


def inside(e, L, U):
    lo, hi = iv(e)
    assert Q(L) < lo <= hi < Q(U), (float(lo), float(hi))


inside(b, ".46991", ".46992")
inside(c, "1.87627", "1.87629")
inside(H, 5947, 5948)
inside(K, -1538, -1537)
low, high = Q("-.570"), Q("-.568")
assert iv(cubic(low))[1] < 0 < iv(cubic(high))[0]
der = [mul(iv(-3 * D1), (1, 1)), mul(iv(6 * D2), (low, high)), mul(iv(3 * Y1), (high**2, low**2))]
assert sum(p[0] for p in der) > 0
# S3.15 gives Q>0. S3.3 gives e_infty=-4 Q/pi. In an orthonormal frame
# F_rt=-2 e_infty/r^3 plus subleading terms. Einstein source at order r^-6.
E = S.symbols("E", real=True)
eta = S.diag(-1, 1, 1, 1, 1)
F = S.zeros(5)
F[1, 0], F[0, 1] = -2 * E, 2 * E
stress = F * eta * F.T
Ric = (stress - eta * (eta * stress).trace() / 6) / 2
assert Ric[0, 0] == 4 * E**2 / 3
print("Armas exact branch: 5947<H<5948, -1538<K<-1537, Q>0, leading Ric_TT =", Ric[0, 0])
