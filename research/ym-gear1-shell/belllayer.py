"""Layer constants by the mixed-orientation comparison. Needs python-flint."""

from bellprice import (
    P,
    bit,
    step,
    sym,
    faces,
    square,
    check,
    Counter,
    product,
    Q,
    ceil,
    root,
)
from qbbridge import I, q, R
from math import prod
from functools import lru_cache

scale = 10**16


def up(x):
    return Q(ceil(x * scale), scale)


def sqrt(x):
    return Q(root(ceil(x * scale**2)), scale)


def real(x):
    return R(x.numerator) / x.denominator


def enclose(x):
    a = int(float(x) * 1e11)
    y = Q(a + 1, 10**11)
    check(real(y) > x, "upper")
    return y


def rod(x, a):
    y = x
    word = 0
    for i in range(4):
        word ^= bit(y, a)
        y = step(y, a)
    return word


def plane():
    bonds = {(x, step(x, i)): bit(x, i) for x in P for i in range(2)}
    bonds.update({(b, a): r for (a, b), r in bonds.items()})
    fan = {x: [(y, bonds[x, y]) for y in P if (x, y) in bonds] for x in P}
    counts = {k: Counter() for k in [4, 6, 8, 10]}

    def extend(z, u, x, y, k, m):
        if z == y and x != u:
            counts[k][m] += 1
        if k < 10:
            for b, p in fan[y]:
                if b != x:
                    extend(z, u, y, b, k + 1, m ^ p)

    for (x, y), m in bonds.items():
        extend(x, y, x, y, 1, m)
    parts = {0: {0: 1}}
    for k in counts:
        C = Counter()
        for j in counts:
            for u, h in parts.get(k - j, {}).items():
                for v, w in counts[j].items():
                    C[u ^ v] += 2 * h * w
        check(all(t % k == 0 for t in C.values()), "integer log")
        parts[k] = {p: t // k for p, t in C.items()}
    check(sum(parts[4].values()) == 96 and sum(parts[6].values()) == 512, "beginning")
    return parts


@lru_cache(None)
def group(k):
    C = pieces[k]
    indices = {}
    B = []
    for m in C:
        if m in indices:
            continue
        orbit = set(sym(m))
        check(all(C[t] == C[m] for t in orbit), "orbit weight")
        indices.update({t: len(B) for t in orbit})
        B.append(m)
    rows = []
    for t in B:
        lines = Counter()
        for m, c in C.items():
            if m ^ t in faces:
                lines[
                    indices[m],
                    faces[m ^ t],
                    min(C[t], c),
                    m.bit_count() == t.bit_count() == k,
                ] += 1
        rows.append(lines)
    print("degree", k, len(C), len(rows), sum(C.values()), flush=True)
    return rows


def schur(k, d, x, h):
    @lru_cache(None)
    def entry(i, m, simple):
        return sqrt(d[i] * m * (x * x if simple else x * h / 4) ** k)

    A = []
    for row in group(k):
        block = Counter()
        for (j, i, c, s), n in row.items():
            block[j] += n * entry(i, c, s)
        A.append([(j, int(v * scale)) for j, v in block.items()])
    z = [scale] * len(A)
    b = Q(1)
    for i in range(15):
        y = [sum(n * z[j] for j, n in a) for a in A]
        b = min(b, max(Q(s, t * scale) for s, t in zip(y, z)))
        z = [1 + v * scale // max(y) for v in y]
    return up(b)


def full(v):
    return (
        (1 - v * v) ** 16
        * prod(
            (1 - 2 * v * (i + j) + 3 * v * v)
            for i, j in product([1, 0, -1, 0], repeat=2)
        )
    ) ** -2


def plane_bounds(h):
    H = real(h)
    x = enclose(q(H))
    r = enclose(q(2 * H))
    v = max(
        [enclose(k * (I(H, k + 1) / I(H, k)) ** 2) for k in (1, 2, 3)]
        + [4 * (h / 10) ** 2]
    )
    z = 2 * I(H, 1) / H
    z2 = I(2 * H, 1) / H
    a, b = [enclose((z2 + s) / (2 * z * z)) for s in (1, -1)]
    D = up((a + b) ** 16 / (1 - r**16))
    d = [
        up(
            a**j * b ** (16 - j)
            + a ** (16 - j) * b**j
            + 2 * (((a + b) * r / 2) ** 16) / (1 - r**16)
        )
        for j in range(17)
    ]
    a = x**4
    G = max(
        1 + 256 * x**14 / (1 - x**14), (1 + a**4 + 2 * (a + a**2 + a**3)) / (1 - a**4)
    )
    M = 2 * x + 2 * x**15 / (1 - x**15)
    C = [
        [t ^ square[P.index(step(p, j))] for t, p in zip(square, P) for j in range(2)],
        [],
    ]
    for p in P:
        y = p
        m = 0
        for n in range(3):
            m ^= square[P.index(y)]
            C[1].append(rod(p, 0) ^ m)
            y = step(y, 0)
    check([len(set(L)) for L in C] == [32, 48], "rectangles and windings")

    def row(L):
        return max(sum(sqrt(d[faces[k ^ l]] * (1 + (k == l))) for k in L) for l in L)

    gr, gw = map(row, C)
    b0 = h / 4
    tail = lambda k, z: (
        full(z) - sum(sum(C.values()) * z**j for j, C in pieces.items() if j < k)
    )
    B = up(tail(8, b0))
    K = 1 + 96 * a + 512 * b0**6 + B
    v0 = sqrt(D * tail(8, v))
    u0 = sum(schur(j, d, x, h) for j in [8, 10]) + sqrt(D * tail(12, v))
    floor = 1 + 64 * Q(".281366") ** 6
    check(q(R("1.19")) > R(".281366"), "floor")
    g = up((a * G + x**6 * max(gr, gw) + u0) / floor)
    m = 2 * x * x + 2 * x**14 / (1 - x**14)
    Z = (
        a * sqrt(96 * G + (32 * M) ** 2)
        + x**6 * sqrt(4 * (32 * gr + 96 * gw))
        + sqrt(B * u0)
    )
    upper = up((1 + 2 * (32 * M * a + 64 * m * x**6 + v0) + Z * Z) / floor**2)
    print(
        "layer", h, *[float(t) for t in [x, v, K, gr, gw, v0, u0, g, upper]], flush=True
    )
    return d, x, enclose(I(H, 3) / I(H, 1)), g, upper, K


if __name__ == "__main__":
    pieces = plane()
    for h in [Q("1.19"), Q("1.20")]:
        plane_bounds(h)
