"""Armas 2612.22142v1 (S1.20)–(S1.30) at actual reference exterior points."""

import sys
from itertools import combinations, permutations
from pathlib import Path

from sympy import I, Matrix, Rational, expand, nsolve, prod, sympify

from interval import Box
from jet import ZERO, Jet

# Reuse the exact solution of the balance equations and the root values.
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "VacuumLens" / "checks"))
import armas_cs as cs
import armas_poles as p
from armas_poles import Y, amp, ar, bounds, d, g, idx, k, pair, sol, subsets, x


def G(z):
    return prod(z - t for t in x)


def transform(z, m):
    j, n = sorted({1, 2, 3} - {m})
    M = x[j] * x[n] - x[0] * x[m]
    N = x[0] * x[m] * (x[j] + x[n]) - x[j] * x[n] * (x[0] + x[m])
    P = x[j] + x[n] - x[0] - x[m]
    return (M * z + N) / (P * z - M)


def evaluate(u, v, ids, f):
    out = ZERO
    for A in subsets(ids):
        l, m = u, v
        for i in A:
            l, m = transform(m, i), transform(l, i)
        out += f(l, m) * prod(-(sol[i] ** 2) for i in A)
    return out


def angular(u, v):
    """Compute Zp,Wp by the full pair and triple sums, including the square in W."""
    delta, lam = u - v, G(u) * G(v)
    Z = -evaluate(u, v, [1, 2, 3], lambda s, t: (t - Y) * (t - d) ** 3 / G(t))
    W = ZERO
    ar0, e0, t0 = {}, {}, {}

    def l(e, z):
        return prod(z - x[m] for m in e)

    def D(e):
        i, j = e
        return (x[i] - x[j]) ** 2

    for i, j in combinations(idx, 2):
        e = frozenset((i, j))
        f = idx - e
        a, Qe = amp(e), pair(Y, e) * pair(d, e) ** 3
        ar0[e] = sum((u - x[m]) * (v - x[m]) / g[m] for m in e) * a
        t0[e] = (1 / (l(f, u) * l(e, v)) - a**2 / (l(e, u) * l(f, v))) * (D(f) * Qe)
        e0[e] = ar0[e] * D(e) / Qe
        w = evaluate(
            u,
            v,
            f if 0 in e else e,
            lambda s, t, e=e: (s - t) ** 2 / (l(e, s) * l(e, t)),
        )
        W -= ar0[e] * Qe * w / delta

    def triple(p1, p2, p3):
        return (
            sum(
                p1[frozenset((i, j))] * p2[frozenset((j, m))] * p3[frozenset((m, i))]
                for i, j, m in permutations(idx, 3)
            )
            / 2
        )

    Z += triple(ar0, ar0, t0)
    W += delta / lam * G(Y) * G(d) ** 3 * triple(e0, e0, e0) / 3
    return (Z * lam).map(expand), (W * lam).map(expand)


def polynomials(u, v):
    """Hp,Kp and the four one-form coefficients, with b,c still symbolic."""
    out = [ZERO] * 6
    for i, a in cs.interpolate(idx - {3}, u):
        for j, b in cs.interpolate(idx - {i}, v):
            for m, z in enumerate(cs.samples(i, j)):
                out[m] += a * b * z
    return [s.map(expand) for s in out]


def real(z):
    z = expand(sympify(z))
    assert not z.has(I), z
    return Box.hull(*bounds(z))


def branch():
    ar.scale = 10**210
    ar.iv.cache_clear()
    # The numerical calculation only supplies a candidate. Certify a bracket
    # inside the monotonic interval with exact rational signs on both sides.
    t = nsolve(ar.cubic(k), k, p.lo, prec=178)
    m = 10**160
    lo, hi = Rational(int(t * m) - 1, m), Rational(int(t * m), m)
    assert p.lo < lo < hi < p.hi
    assert ar.iv(ar.cubic(lo))[1] < 0 < ar.iv(ar.cubic(hi))[0]
    ar.variable_ranges[k] = (lo, hi)
    ar.iv.cache_clear()
    P = Matrix.hstack(p.time, p.phi, p.psi)
    return real(k), [[real(z) for z in row] for row in P.tolist()], real(p.dp)


def fields(u, v):
    assert x[0] < u < x[1] < v < x[2]
    u, v = Jet(u, 1), Jet(v, 0, 1)
    a, b = polynomials(u, v), polynomials(v, u)
    z, w = angular(u, v)
    zb, wb = angular(v, u)
    # Independent algebraic checks through second order before the balance equations.
    for z0 in (
        a[1] + b[1],
        w + wb,
        z * zb + w**2 - G(u) * G(v) * (a[0] * b[0] + a[1] ** 2),
    ):
        for c in z0.components():
            assert expand(c) == 0, expand(c)
    return [s.map(real) for s in (u, v, *a, *b, z, zb, w)]
