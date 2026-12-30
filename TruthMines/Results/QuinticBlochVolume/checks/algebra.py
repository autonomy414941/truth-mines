"""Exact arithmetic for the S5 cycle. Python 3.10+ with no dependencies."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import isqrt, prod

from cycle import CHAIN, LABELS


if not __debug__:
    raise RuntimeError("Checks require assertions")


# Z[t]/(t^5-2*t^3-t^2+1).
ZERO = (0, 0, 0, 0, 0)
ONE = (1, 0, 0, 0, 0)
T = (0, 1, 0, 0, 0)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def sub(a, b):
    return add(a, neg(b))


def scale(a, n):
    return tuple(n*x for x in a)


@lru_cache(maxsize=None)
def mul(a, b):
    v = [0]*9
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    for i in range(8, 4, -1):
        v[i-5] -= v[i]
        v[i-3] += v[i]
        v[i-2] += 2*v[i]
    return tuple(v[:5])


def power(a, j, m=0):
    def reduce(v):
        return tuple(x % m for x in v) if m else v

    z = ONE
    while j:
        if j & 1:
            z = reduce(mul(z, a))
        a = reduce(mul(a, a))
        j //= 2
    return z


def sign(row):
    return (-1)**sum(x > y for x, y in combinations(row, 2))


def det(matrix):
    n = len(matrix)
    return sum(sign(p)*prod(matrix[i][p[i]] for i in range(n))
               for p in permutations(range(n)))


def norm(a):
    return det([mul(a, power(T, j)) for j in range(5)])


def field():
    assert norm((0, -2, -6, 0, 5)) == -4511
    assert 4511 == 13*347
    assert all(n % i for n in (13, 347) for i in range(2, isqrt(n)+1))
    for p in (2, 3):
        # X^(p^2)-X is a unit in the quotient, excluding all
        # irreducible factors of degrees one and two.
        assert norm(sub(power(T, p**2, p), T)) % p
    units = (T, (1, 1, 0, -1, 0), (-1, 1, 2, 0, -1))
    assert all(abs(norm(u)) == 1 for u in units)
    rows = []
    for u in units:
        v = sub(power(u, 242, 9), ONE)
        assert all(x % 3 == 0 for x in v)
        rows.append(tuple(x//3 for x in v))
    assert any(det([[row[j] for j in cols] for row in rows]) % 3
               for cols in combinations(range(5), 3))
    print("D = -4511, inert at 2 and 3, unit rows", rows)


def canonical(g):
    return max(g, tuple(map(neg, g)))


def inverse(g):
    return (g[0], neg(g[1]), neg(g[2]), neg(g[3]))


def compose(g, h):
    """Projective product for labels with denominator two."""
    a, b, c, d = g
    e, f, j, k = h

    def component(w, x, y, z):
        v = add(add(mul(w, e), mul(x, f)), add(mul(y, j), mul(z, k)))
        assert all(t % 2 == 0 for t in v)
        return tuple(t//2 for t in v)

    return canonical((component(a, neg(b), neg(c), neg(d)), component(b, a, neg(d), c),
                      component(c, d, a, neg(b)), component(d, neg(c), b, a)))


def triangle(ids):
    """Canonical alternating homogeneous-bar face modulo translation."""
    images = []
    for i in ids:
        vertices = [compose(inverse(LABELS[i]), LABELS[j]) for j in ids]
        images.append((tuple(sorted(vertices)), sign(vertices)))
    key, parity = min(images)
    assert (key, -parity) not in images
    return key, parity


def cycle():
    assert LABELS[0] == (scale(ONE, 2), ZERO, ZERO, ZERO)
    assert len(set(map(canonical, LABELS))) == len(LABELS) == 37
    assert sum(abs(w) for w, *_ in CHAIN) == 220 and len(CHAIN) == 49
    for g in LABELS:
        assert len(g) == 4 and all(len(a) == 5 for a in g)
        assert all(len({x % 2 for x in col}) == 1 for col in zip(*g))
        v = ZERO
        for a in g:
            v = add(v, mul(a, a))
        assert v == scale(ONE, 4)
        assert compose(g, inverse(g)) == LABELS[0]
    counts = Counter()
    for w, i, j, k in CHAIN:
        assert 0 < i < j < k < len(LABELS)
        vertices = (0, i, j, k)
        for s in range(4):
            key, parity = triangle(vertices[:s]+vertices[s+1:])
            counts[key] += (-1)**s*w*parity
    assert all(v == 0 for v in counts.values())
    print(len(LABELS), "norm-one labels,", len(CHAIN), "simplices,",
          len(counts), "oriented face orbits cancel")


# Arithmetic in F(i). All the displayed projective coordinates are integral.
def cmul(x, y):
    a, b = x
    c, d = y
    return (sub(mul(a, c), mul(b, d)), add(mul(a, d), mul(b, c)))


def csub(x, y):
    return (sub(x[0], y[0]), sub(x[1], y[1]))


def column(g):
    a, b, c, d = g
    return ((add(scale(a, 2), c), add(scale(b, 2), d)),
            (sub(a, scale(c, 2)), sub(scale(d, 2), b)))


def minor(x, y):
    return csub(cmul(x[0], y[1]), cmul(x[1], y[0]))


def ratios():
    points = list(map(column, LABELS))
    for w, i, j, k in CHAIN:
        a, b, c, d = (points[l] for l in (0, i, j, k))
        u = cmul(minor(a, c), minor(b, d))
        v = cmul(minor(a, d), minor(b, c))
        assert cmul(minor(a, b), minor(c, d)) == csub(u, v)
        assert u != v and (ZERO, ZERO) not in (u, v)
        yield w, u, v


# The specialization at t=9 and i=4, then an F_3-valued functional.
TABLE = (0, 0, 0, 1, 1, 1, 2, 2, 1, 0, 2, 1, 1, 2, 2, 2, 0)


def residue(z):
    return sum((x+4*y)*9**k for k, (x, y) in enumerate(zip(*z))) % 17


def functional():
    assert (9**5-2*9**3-9**2+1) % 17 == (4**2+1) % 17 == 0
    assert TABLE[0] == TABLE[1] == 0 and TABLE[4] == 1
    for x in range(2, 17):
        assert (TABLE[x]+TABLE[1-x]) % 3 == 0
        assert (TABLE[x]+TABLE[pow(x, -1, 17)]) % 3 == 0
        for y in range(2, 17):
            z = y*pow(x, -1, 17) % 17
            v = (1-x)*pow(1-y, -1, 17) % 17
            assert (TABLE[x]-TABLE[y]+TABLE[z]-TABLE[z*v % 17]+TABLE[v]) % 3 == 0
    total = 0
    for w, u, v in ratios():
        a, b = residue(u), residue(v)
        assert a or b
        if b:
            total += w*TABLE[a*pow(b, -1, 17) % 17]
    assert total % 3 == 1
    print("reduced Bloch functional at 17 on the cycle and on [i]:", total % 3, TABLE[4])


if __name__ == "__main__":
    field()
    cycle()
    functional()
