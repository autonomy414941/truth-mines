"""Exact local-data checks for the quadratic-transfer note.

Only finite arithmetic is tested. The projective comparison, fixed part
and geometric supports are proved in the accompanying paper.
"""

from collections import Counter
from itertools import permutations
from math import gcd

U = tuple(i for i in range(36) if gcd(i, 36) == 1)
T = tuple(i for i in U if i % 3 == 1)


def require(test, *args):
    if not test:
        raise ArithmeticError(args)


def mul(x, g):
    return tuple(g * z % 36 for z in x)


def total(x, g):
    a = mul(x, g)
    require(0 not in a and sum(a) % 36 == 0, a)
    return sum(a) // 36


def e(u):
    return min(u % 36, -u % 36)


def data(a):
    """Compute local data without choosing roots of unity numerically."""
    s = total(a, 1)
    b = tuple(a[0] + u for u in a[1:])
    orders = tuple(sorted(e(y) for y in b))
    sign = (-1) ** (s + sum(18 < y < 54 for y in b))
    require(0 not in orders, a)
    return orders, 0 if 18 in orders else sign


P = (7, 9, 9, 11)
V = (3, 15, 25, 29)
PP = (1, 1, 7, 9)
VV = (3, 7, 13, 13)
TABLE = (
    ((2, 4, 14, 16), 16, 6, (1, 1, 2, 14), 1),
    ((2, 4, 14, 16), 6, 16, (2, 4, 6, 6), -1),
    ((6, 8, 10, 12), 16, 14, (1, 1, 6, 10), 1),
    ((6, 8, 10, 12), 14, 16, (2, 2, 6, 8), 1),
    ((1, 5, 13, 17), 14, 6, (1, 2, 2, 13), 1),
    ((1, 5, 13, 17), 6, 14, (1, 5, 6, 6), -1),
    ((3, 7, 11, 15), 10, 14, (3, 4, 4, 7), 1),
    ((3, 7, 11, 15), 14, 10, (2, 2, 3, 11), 1),
    (P, 16, 16, PP, 1),
    (V, 8, 4, VV, -1),
)


def local_checks():
    n = 0
    for b, u, v, a, sig in TABLE:
        require(sorted(Counter(a).values()) == [1, 1, 2], a)
        repeated = next(i for i in a if a.count(i) == 2)
        require(e(4 * repeated) == e(2 * u) != v, a)
        expected = (2, 1, 1) if a == VV else (1, 2, 2)
        require(tuple(total(mul(a, 2), g) for g in (1, 7, 13)) == expected, a)
        for g in U:
            below = mul(b, g)
            above = mul(a, 2 * g)
            ug, vg = e(g * u), e(g * v)
            require(data(below) == (tuple(sorted((18, ug, vg))), 0), b, g)
            require(ug not in (0, 9, 18) and vg not in (0, 18), b, g)
            predicted = tuple(sorted((e(2 * ug), vg, vg))), 1 if ug > 9 else -1
            for z in permutations(above):
                require(data(z) == predicted, z, g, predicted, data(z))
            require(g != 1 or predicted[1] == sig, a)
            require(max(predicted[0]) < 18, above)
            n += 1
    return n


def twist_checks():
    require(T == (1, 7, 13, 19, 25, 31), T)
    D = (1, -1, 1, 1, 1, -1)
    R = (1, -1, 1, -1, 1, -1)
    columns = (
        (mul(PP, 2), (1, 2, 2, 1, 2, 2)),
        (P, (1, 2, 2, 3, 2, 2)),
        (mul(VV, 2), (2, 1, 1, 2, 1, 1)),
        (V, (2, 3, 1, 2, 1, 3)),
    )
    for row, expected in columns:
        require(tuple(total(row, g) for g in T) == expected, row)

    def wt(a, g):
        s = total(a, g)
        return sorted([1] * (3 - s) + [-1] * (s - 1))

    for g in U:
        l = 1 if g in T else -1
        j = T.index(l * g % 36)
        d, r = l * D[j], l * R[j]
        require(wt(V, g) == [w + d - l for w in wt(mul(VV, 2), g)], g)
        require(wt(mul(PP, 2), g) == [w + d - r for w in wt(P, g)], g)
        x, y = list(P), list(V)
        for t, u in ((7, 29), (11, 25)):
            require(t + u == 36)
            x.remove(t)
            y.remove(u)
        require(x + y == [9, 9, 3, 15], x, y)
        require(total(x + y, g) == 2 - r, g)
    return len(U)


def triple_checks():
    a, b = (1, 2, 2, 13), (1, 5, 6, 6)
    x, y, z = [sorted(mul(r, 2 * g)) for r, g in zip((a, b, b), (1, 7, -13))]
    rows = tuple(tuple(t) for t in (x, y, z))
    require(y == [12, 12, 14, 34] and z == [10, 14, 24, 24], y, z)
    for src, dst, t in ((x, y, 1), (x, z, 13), (y, z, 6), (y, z, 6)):
        src.remove(2 * t)
        dst.remove(36 - 2 * t)
    require(len(x + y + z) == 4)
    for g in U:
        f = sorted(total(r, g) for r in rows)
        require(f in ([1, 2, 2], [2, 2, 3]), g, f)
        require(total(x + y + z, g) == sum(f) - 4, g)
    return len(U)


def lower_checks():
    for a, b in (((1, 1, 2, 14), (1, 3, 2)), ((1, 2, 2, 13), (1, 2, 3)),
                 ((2, 4, 6, 6), None)):
        d = gcd(18, *a)
        n = 18 // d
        profile = {}
        rank = 12
        for q in range(2, n):
            if n % q:
                continue
            row = tuple(sorted(t // d % q for t in a if t // d % q))
            if len(row) > 2:
                profile[q] = row
                rank += (len(row) - 2) * sum(gcd(i, q) == 1 for i in range(q))
        require(rank == 2 - 2 * n + sum(n - gcd(t // d, n) for t in a), a, rank)
        if b is None:
            require(not profile, a)
        else:
            require(profile[3] == profile[6] == (1, 1, 2, 2), a)
            require(profile[9] in ((1, 1, 2, 5), (1, 2, 2, 4)), a)
            require(tuple(total(mul(profile[9], 4), g) for g in (1, 7, 13)) == b, a)
    return 3


if __name__ == "__main__":
    print("quadratic comparisons over all conjugates:", local_checks())
    print("CM twists and pair sweep:", twist_checks())
    print("triple sweep:", triple_checks())
    print("lower-order and genus tables:", lower_checks())
