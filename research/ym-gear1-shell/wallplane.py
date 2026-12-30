"""Parity and power estimates on the plane. Run alongside wallopen and belllayer."""

from wallopen import (
    words,
    envelope,
    sym,
    P,
    step,
    bit,
    faces,
    Counter,
    check,
    sqrt,
    up,
    Q,
    full,
)
from belllayer import scale, rod, square, I, q
from functools import lru_cache
from math import prod, comb, factorial
from itertools import product
from qbbridge import R


@lru_cache(None)
def islands(m):
    if not m:
        return frozenset()
    junctions = {x: 0 for x in P}
    for x in P:
        for i in (0, 1):
            t = bit(x, i)
            if t & m:
                junctions[x] |= t
                junctions[step(x, i)] |= t
    if max(a.bit_count() for a in junctions.values()) > 2:
        return None
    components = set()
    while m:
        c = m & -m
        w = 0
        while c != w:
            w = c
            for a in junctions.values():
                if c & a:
                    c |= a
        components.add(c)
        m ^= c
    return frozenset(components)


@lru_cache(None)
def orbits(k):
    D = words()[0][k]
    ids = {}
    reps = []
    rings = {m: islands(m) if m.bit_count() == k else None for m in D}
    for m, c in D.items():
        if m not in ids:
            for t in set(sym(m)):
                check(D[t] == c, "multiplicity")
                ids[t] = len(reps)
            reps.append(m)
    check(len(ids) == len(D), "orbits")
    groups = []
    for m in reps:
        row = Counter()
        for t, c in D.items():
            j = faces.get(m ^ t)
            if j is None:
                continue
            v = min(c, D[m])
            a, b = rings[m], rings[t]
            if a is not None and b is not None:
                v = 2 ** len(a & b)
            row[ids[t], min(j, 16 - j), v, m.bit_count() == t.bit_count() == k] += 1
        groups.append(tuple(row.items()))
    print("tiles", k, len(D), len(reps), flush=True)
    return groups


def schur(k, d, h, x):
    @lru_cache(None)
    def bound(j, v, f):
        return int(scale * sqrt(d[j] * v * (x * x if f else x * h / 4) ** k))

    rows = []
    for group in orbits(k):
        b = Counter()
        for (l, j, v, f), n in group:
            b[l] += n * bound(j, v, f)
        rows.append(tuple(b.items()))
    z = [scale] * len(rows)
    price = 1
    for _ in range(14):
        y = [sum(z[j] * w for j, w in row) for row in rows]
        price = min(price, max(Q(v, w * scale) for v, w in zip(y, z)))
        largest = max(y)
        z = [v * scale // largest + 1 for v in y]
    return up(price)


def density(v):
    # Euler derivatives up to fourth order from log derivative of the Bass product
    def expand(s, t):
        return [s * v + 2**i * t * v * v + (i == 0) for i in range(5)]

    g = [0] * 4
    for s, t, w in [(0, -1, 16)] + [
        (-2 * (i + j), 3, 1) for i, j in product([1, 0, -1, 0], repeat=2)
    ]:
        d = expand(s, t)
        a = []
        for k in range(4):
            b = sum(comb(k, i) * d[k - i] * a[i] for i in range(k))
            a.append((d[k + 1] - b) / d[0])
            g[k] -= 2 * w * a[k]
    z = [full(v)]
    for k in range(4):
        z.append(sum(comb(k, i) * z[i] * g[k - i] for i in range(k + 1)))
    return z


def measure(j):
    d, x, v, D = envelope(j)
    Gp = 1 + 256 * x**14 / (1 - x**14)
    y = x**4
    Gw = (1 + y**4 + 2 * (y + y * y + y**3)) / (1 - y**4)
    m = 2 * x + 2 * x**15 / (1 - x**15)
    E = 2 * x * x + 2 * x**14 / (1 - x**14)
    G = max(Gp, Gw)
    h = Q(j, 100)
    L = 1 + 64 * Q(".281366") ** 6
    rec = [t ^ square[P.index(step(p, i))] for p, t in zip(P, square) for i in [0, 1]]
    wnd = []
    for p in P:
        r = rod(p, 0)
        u = p
        for _ in range(3):
            r ^= square[P.index(u)]
            u = step(u, 0)
            wnd.append(r)

    def moment(fam):
        return max(
            sum(sqrt(d[faces[a ^ b]] * (1 + (a == b))) for a in fam) for b in fam
        )

    zr, zw = map(moment, (rec, wnd))
    T = words()[0]
    J = density(v)
    assert J[0] > 1

    def tail(i, cut):
        return J[i] - sum(
            sum(c.values()) * v**k * k**i for k, c in T.items() if k < cut
        )

    s2 = tail(2, 8)
    pi = {k: schur(k, d, h, x) for k in [8, 10, 12]}
    U = [
        up(sum(k**i * z for k, z in pi.items()) + sqrt(D * tail(2 * i, 14)))
        for i in range(3)
    ]
    B = full(h / 4) - 1 - 96 * (h / 4) ** 4 - 512 * (h / 4) ** 6
    t = sqrt(D * tail(0, 14))
    for k in pi:
        t += sum(
            sqrt(c * d[faces[m]] * (x**2 if m.bit_count() == k else v) ** k)
            for m, c in T[k].items()
            if m in faces
        )
    Z = x**4 * sqrt(96 * G) + x**6 * sqrt(4 * (32 * zr + 96 * zw)) + sqrt(B * U[0])
    Rmax = up(((1 + 32 * m * x**4 + 64 * E * x**6 + t) ** 2 + Z**2) / L**2)
    r = up((x**4 * G + x**6 * max(zr, zw) + U[0]) / L)
    K = 1 + 96 * x**4 + 512 * (h / 4) ** 6 + B
    print(
        "plane",
        j,
        *[round(float(a), 10) for a in [x, D, Gp, Gw, zr, zw, Rmax, r, K, s2, *U]],
        flush=True,
    )
    assert Gp < Q("1.000006") and Gw < Q("1.013")
    caps = (
        ".281367 113.566 6.984 9.971 1.262905 .017279 5.551 .000888 .006535 .05994 .57508"
        if j == 119
        else ".283479 121.448 7.148 10.190 1.288291 .018462 6.242 .001003 .007219 .06646 .64059"
    )
    assert all(
        a < Q(c)
        for a, c in zip([x, D, zr, zw, Rmax, r, K, s2, *U], caps.split(), strict=True)
    )


def point(a):
    # Bessel ratios and all spin powers of one Wilson square
    z = [R(1)] + [(k + 1) * I(a, k + 1) / I(a, 1) for k in range(1, 9)]
    return [
        sum(
            (comb(i, u) - (comb(i, u - 1) if u else 0)) * z[i - 2 * u]
            for u in range(i // 2 + 1)
        )
        for i in range(9)
    ]


def local():
    a, b = R("1.19"), R("1.20")
    x = q(b)
    m = 2 * x
    ell = 2 * q(a)
    P = 1 + 3 * I(b, 3) / I(b, 1)
    assert q(a) > R(".281366") and P < R("1.167")
    assert 2 / a < R("1.681") and 2 / a + 2 * I(b, 3) / I(b, 2) - ell < R("1.51")
    delta = ell * (2 / b + 2 * I(a, 3) / I(a, 2) - m)
    diff = 12 * (x - I(a, 3) / I(a, 2)) / a
    assert delta > 0 and P * diff < delta**2 + 2 * ell**2 * delta
    B = [R(1)] + [R(0)] * 8
    first = point(a)
    for t in range(1, 101):
        last = point(a + t * (b - a) / 100)
        for k in range(2, 9):
            r = sum(
                comb(k, i)
                * (-1) ** (k - i)
                * first[1].union(last[1]) ** (2 * (k - i))
                * first[i].union(last[i]) ** 2
                for i in range(k + 1)
            )
            B[k] = B[k].max(abs(r).upper())
        first = last
    assert B[2] < R("1.256")
    cap = "1 .00000023 20.081 1.992 1220 382 124357 82062 18077342".split()
    for k in range(1, 9):
        M = R(0)
        for t in product(*(range(1 + k // i) for i in range(1, k + 1))):
            if sum(i * j for i, j in enumerate(t, 1)) != k:
                continue
            n = sum(t)
            c = (
                factorial(16)
                * factorial(k)
                // (
                    factorial(16 - n)
                    * prod(factorial(i) ** j * factorial(j) for i, j in enumerate(t, 1))
                )
            )
            A = prod(B[i] ** j for i, j in enumerate(t, 1) if j)
            F = prod(
                ((B[i - 1] * B[i + 1]).sqrt() if i % 2 else B[i]) ** j
                for i, j in enumerate(t, 1)
                if j
            )
            M += c * (A + F * ((1 - x ** (16 - n)) ** (-2) - 1))
        print("moment", k, float(M))
        assert M < R(cap[k])


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Use assertions")
    local()
    for j in (119, 120):
        measure(j)
