"""Two exact alternating cycles and their signed reductions at 41.

Each command takes one argument C or F. Standard library only.
"""

import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations

import data

if not __debug__ or sys.argv[-1] not in ("C", "F"):
    raise SystemExit("Pass C or F with assertions enabled")

C = sys.argv[-1] == "C"
LABELS = data.C_LABELS if C else data.F_LABELS
CHAIN = data.C_CHAIN if C else data.F_CHAIN
N = 4 if C else 6
ZERO = (0,)*N
ONE = (1,)+(0,)*(N-1)
Y = (0, 1)+(0,)*(N-2)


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
    # y^2=y+1, t^2=3y in C or t^3=3t+2(y-1) in F.
    v = [0]*N

    def term(i, j, w):
        if i >= 2:
            term(i-1, j, w)
            term(i-2, j, w)
        elif j >= N//2:
            if C:
                term(i+1, j-2, 3*w)
            else:
                term(i, j-2, 3*w)
                term(i+1, j-3, 2*w)
                term(i, j-3, -2*w)
        else:
            v[i+2*j] += w

    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if x*y:
                term(i % 2 + j % 2, i//2 + j//2, x*y)
    return tuple(v)


def sign(row):
    return (-1)**sum(x > y for x, y in combinations(row, 2))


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
    assert len(set(map(canonical, LABELS))) == len(LABELS) == (229 if C else 207)
    assert sum(abs(w) for w, *_ in CHAIN) == (876 if C else 3463)
    assert len(CHAIN) == (447 if C else 328)
    for g in LABELS:
        assert len(g) == 4 and all(len(a) == N for a in g)
        a, b, c, d = g
        s = sub(b, a)
        assert all(x % 2 == 0 for x in sub(sub(c, a), mul(Y, s)) + sub(sub(c, d), s))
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


# Arithmetic in the quadratic extension by i. All the displayed projective coordinates are integral.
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


L = (1, 0, 1, 2, 0, 2, 1, 2, 0, 0, 1, 1, 1, 1, 1, 2, 1, 0, 2, 2, 1,
     2, 0, 2, 2, 1, 0, 2, 0, 0, 0, 0, 0, 1, 1, 2, 0, 2, 1, 2, 0)


def functional():
    q = 41
    assert L[0] == 1 and L[1] == 0 and len(L) == q
    for x in range(2, q):
        assert (L[x]+L[1-x]) % 3 == 1
        assert (L[x]+L[pow(x, -1, q)]) % 3 == 0
        for y in range(2, q):
            z = y*pow(x, -1, q) % q
            v = (1-x)*pow(1-y, -1, q) % q
            assert (L[x]-L[y]+L[z]-L[z*v % q]+L[v]) % 3 == 0

    y = 7 if C else 35
    assert (y*y-y-1) % q == 0
    result = []
    for t in ([12, 29] if C else [10, 11, 20]):
        assert (t*t-3*y if C else t**3-3*t-2*(y-1)) % q == 0
        for i in (9, 32):
            assert (i*i+1) % q == 0

            def reduce(z):
                return sum((a+i*b)*y**(j % 2)*t**(j//2)
                           for j, (a, b) in enumerate(zip(*z))) % q

            total = 0
            for w, u, v in ratios():
                a, b = reduce(u), reduce(v)
                assert a or b
                total += w*(L[a*pow(b, -1, q) % q] if b else -1)
            result.append(total % 3)
    assert result == ([0, 0, 1, 1] if C else [0, 0, 0, 0, 1, 1])
    print("signed specialization", result)


def orientation():
    # F_41[x]/(x^3-3x-12) at y=7.
    assert all((x**3-3*x-12) % 41 for x in range(41))

    def times(a, b):
        z = [0]*5
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                z[i+j] += u*v
        for k in (4, 3):
            z[k-2] += 3*z[k]
            z[k-3] += 12*z[k]
        return tuple(x % 41 for x in z[:3])

    def frob(a):
        x = a
        for _ in range(40):
            x = times(x, a)
        return x

    a = (0, 1, 0)
    c = frob(a)
    b = frob(c)
    assert frob(b) == a
    assert times(times(sub(a, b), sub(b, c)), sub(c, a)) == (22, 0, 0)
    assert (6*12-7*22) % 41 == 0
    assert (41**2-1)//30 == 56
    assert 56*((0-1)*2) % 3 == 2*(0+0+1) % 3 == 2
    print("oriented discriminant 22, both determinant residues 2 up to a common unit")


if __name__ == "__main__":
    cycle()
    functional()
    orientation()
