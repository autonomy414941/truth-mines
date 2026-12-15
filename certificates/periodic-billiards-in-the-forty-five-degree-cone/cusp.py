"""Rational linear certificates near the thin endpoint (closed polyhedral cover)."""

from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import gcd, lcm
from functools import reduce, lru_cache


def differences(words):
    result = {}
    for name, (upper, lower) in words.items():
        gaps = set()
        for high, low in product(upper, lower):
            gap = Counter(dict(high))
            gap.subtract(dict(low))
            gaps.add(tuple(sorted((key, value) for key, value in gap.items() if value)))
        result[name] = sorted(gaps)
    return result


# Coordinates (1,u,d,a), all integers after homogenization.
def integral(x, sign=1):
    ll = lcm(*(F(i).denominator for i in x))
    nums = [int(i * ll) for i in x]
    g = reduce(gcd, nums, 0) or 1
    return tuple(i // g * sign for i in nums)


def val(h, v):
    return sum(i * j for i, j in zip(h, v))


def strip(poly, plane):
    """Clip a bounded 3-polytope, retaining every vertex and its tight planes."""
    vals = [val(plane, v) for v, act in poly]
    if min(vals) > 0:
        return poly
    if max(vals) < 0:
        return []
    out = {
        v: act | {plane} if s == 0 else act for s, (v, act) in zip(vals, poly) if s >= 0
    }
    for (p, S), sp in zip(poly, vals):
        if sp <= 0:
            continue
        for (q, T), sq in zip(poly, vals):
            if sq >= 0:
                continue
            C = S & T
            # An edge in three-space is cut out by two independent
            # active normals, also on a lower-dimensional polytope.
            if len(C) < 2:
                continue
            ref = next(iter(C))
            if not any(
                ref[i] * h[j] != ref[j] * h[i]
                for h in C
                for i, j in ((1, 2), (1, 3), (2, 3))
            ):
                continue
            v = tuple(sp * b - sq * a for a, b in zip(p, q))
            g = reduce(gcd, v)
            v = tuple(x // g for x in v)
            out[v] = out.get(v, frozenset()) | C | {plane}
    return list(out.items())


def make_box(U, V, A):
    b = [U, V, (0, A)]
    hs = [
        integral((-v, *[int(i == j) for i in range(3)]), 1 if side == 0 else -1)
        for j, pair in enumerate(b)
        for side, v in enumerate(pair)
    ]
    return [
        (w, frozenset(h for h in hs if val(h, w) == 0))
        for a in product(*b)
        for w in [integral((1, *a))]
    ]


def covered(poly, ws):
    """Test the prism above a=0 by recursive unions of closed polyhedra."""
    if not poly or not any(v[3] for v, s in poly):
        return True
    options = []
    for name, hs in ws:
        cuts = []
        for h in hs:
            vals = [val(h, v) for v, act in poly]
            if min(vals) >= 0:
                continue
            if max(vals) <= 0:
                break
            cuts.append(h)
        else:
            if not cuts:
                return True
            options.append((len(cuts), name, cuts))
    if not options:
        return False
    opts = sorted(options)
    _, _, cuts = opts[0]
    rest = [(name, hs) for _, name, hs in opts[1:]]
    pos = poly
    for h in cuts:
        if not pos:
            break
        neg = strip(pos, tuple(-i for i in h))
        if not covered(neg, rest):
            return False
        pos = strip(pos, h)
    return True


@lru_cache(None)
def info(e):
    C = 0
    L = [0] * 3
    Q = [0] * 6
    for (k, m, n, z), v in e:
        if k == 0:
            for j, s in enumerate((m, n, z)):
                L[j] += v * s
        elif k == 2:
            C += v
            for j, s in enumerate(
                (m * m, 2 * m * n, 2 * m * z, n * n, 2 * n * z, z * z)
            ):
                Q[j] -= v * s
        else:
            raise ArithmeticError("phase outside quarter turns")
    return C, L, Q


def mulrange(A, B):
    return (min(i * j for i, j in product(A, B)), max(i * j for i, j in product(A, B)))


def sqrange(A):
    return (0 if A[0] <= 0 <= A[1] else min(x * x for x in A), max(x * x for x in A))


A = F(1, 8192)


def planes(words, U, V):
    au = max(map(abs, U))
    ad = max(map(abs, V))
    rr = [(1, 1), U, V, sqrange(U), mulrange(U, V), sqrange(V)]

    @lru_cache(None)
    def r(t):
        k, m, n, z = t
        return max(abs(m + n * x + z * y) for x, y in product(U, V)) ** 3

    out = []
    corners = list(product(U, V, (0, A)))
    for name, es in words.items():
        hset = set()
        for e in es:
            c, L, Q = info(e)
            if c < 0:
                break
            # Coarse skip using |sin(s)-sin(t)| <= |s-t|.
            if c > 0 and c > A * sum(
                abs(v) * (abs(k[1]) + abs(k[2]) * au + abs(k[3]) * ad) for k, v in e
            ):
                continue
            K = sum(abs(v) * r(k) for k, v in e) / 6
            floor = (
                sum(min(coef * lo, coef * hi) for (lo, hi), coef in zip(rr, Q))
                * F(1, 2)
                - A * K
            )
            # Strict excess floor including a uniform positive buffer.
            b = (floor * 128).__floor__() - 1
            h = integral((L[0] + c / A, L[1], L[2], F(b, 128)))
            v0 = [h[0] + h[1] * u + h[2] * d + h[3] * a for u, d, a in corners]
            if min(v0) >= 0:
                continue
            if max(v0) <= 0:
                break
            hset.add(h)
        else:
            out.append((name, sorted(hset)))
    return out


def verify_cusp(words):
    gaps = differences(words)

    def count(U, V, depth):
        if covered(make_box(U, V, A), planes(gaps, U, V)):
            return 1
        if depth >= 14:
            raise ArithmeticError(f"uncovered thin box {U}, {V}")
        if (U[1] - U[0]) > 24 * (V[1] - V[0]):
            mid = sum(U) / 2
            return count((U[0], mid), V, depth + 1) + count((mid, U[1]), V, depth + 1)
        mid = sum(V) / 2
        return count(U, (V[0], mid), depth + 1) + count(U, (mid, V[1]), depth + 1)

    return count((F(0), F(2)), (-F(1, 64), F(1, 64)), 0)
