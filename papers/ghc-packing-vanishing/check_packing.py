"""Exact small-dimensional checks for packing complexes and Koszul duality."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt, prod


def check(test, data):
    if not test:
        raise ArithmeticError(data)


def excess(d, p):
    spectral = max(d - 1, (1 + isqrt(1 + 4 * p * d * (d - 1))) // 2)
    return min(spectral, p + d - 1 - int(p >= d))


def rank(vectors):
    # Sparse elimination over the rationals.
    pivots = {}
    for v in vectors:
        a = {key: Fraction(val) for key, val in v.items() if val}
        while a:
            i = min(a)
            c = a[i]
            if i not in pivots:
                pivots[i] = {k: x / c for k, x in a.items()}
                break
            for k, x in pivots[i].items():
                y = a.get(k, 0) - c * x
                if y:
                    a[k] = y
                else:
                    a.pop(k, None)
    return len(pivots)


def boundary(face):
    return {face[:i] + face[i + 1:]: (-1) ** i for i in range(len(face))}


def vertices(ds, ns):
    # Bit masks with disjoint fields for the label sets.
    offset = 0
    parts = []
    for d, n in zip(ds, ns):
        bits = [1 << (offset + j) for j in range(n)]
        parts.append([sum(s) for s in combinations(bits, d)])
        offset += n
    return list(map(sum, product(*parts)))


def pack(vs, p, used=0, start=0):
    if p == 0:
        yield ()
        return
    for j in range(start, len(vs)):
        if vs[j] & used:
            continue
        for rest in pack(vs, p - 1, used | vs[j], j + 1):
            yield (j,) + rest


def score(ds, ns, p):
    rs = [n - d * p for d, n in zip(ds, ns)]
    check(all(r >= d for r, d in zip(rs, ds)), (rs, ds))
    fractions = [Fraction(0)]
    for i, (d, r) in enumerate(zip(ds, rs)):
        if d > 1:
            fractions.append(Fraction(d * (d - 1), r * (r - 1)))
        for j in range(i):
            fractions.append(Fraction(d * ds[j], r * rs[j]))
    return prod(comb(r, d) for r, d in zip(rs, ds)), max(fractions)


def matching(ds, ns, p):
    vs = vertices(ds, ns)
    D, beta = score(ds, ns, p)
    faces = list(pack(vs, p))
    extensions = list(pack(vs, p + 1))
    z = {face: ((73 * i + i * i) % 29) - 14 for i, face in enumerate(faces)}
    norm = sum(x * x for x in z.values())
    link = defaultdict(dict)
    for face, x in z.items():
        for i, (b, sign) in enumerate(boundary(face).items()):
            link[b][face[i]] = sign * x
    down = sum(sum(v.values()) ** 2 for v in link.values())
    up = sum(sum(sign * z[f] for f, sign in boundary(e).items()) ** 2 for e in extensions)
    local = sum(x * y for v in link.values() for i, x in v.items()
                for j, y in v.items() if vs[i] & vs[j])
    check(p * norm == sum(x * x for v in link.values() for x in v.values()), "mass")
    check(D * norm + local == down + up, "Laplacian")
    check(down + up >= D * (1 - p * beta) * norm, "spectrum")
    betti = len(faces) - rank(map(boundary, faces)) - rank(map(boundary, extensions))
    check(betti >= 0 and (p * beta >= 1 or betti == 0), (ds, ns, p, betti))
    print("packing", ds, ns, "index", p, "p*beta", p * beta, "Betti", betti)
    return betti


def pack_checks():
    check(matching([2], [4], 1) == 2, "square of side 2")
    check(matching([2], [9], 3) == 42, "square of side 3")
    for case in [([2], [5], 1), ([2], [7], 2), ([3], [7], 1),
                 ([3], [9], 2), ([1, 1], [3, 4], 2), ([1, 1], [4, 4], 2),
                 ([1, 1, 1], [3, 3, 3], 2), ([2, 1], [5, 3], 1)]:
        matching(*case)


def compositions(n, t):
    if n == 1:
        if t >= 0:
            yield (t,)
        return
    for i in range(t + 1):
        for a in compositions(n - 1, t - i):
            yield (i,) + a


def plus(a, b):
    return tuple(i + j for i, j in zip(a, b))


def koszul(n, d, equations):
    u = len(equations)
    shifts = [sum(next(iter(f))) for f in equations]
    for b, f in zip(shifts, equations):
        check(1 <= b <= d and all(sum(m) == b for m in f), f)
    total = sum(shifts) - n

    def columns(q, degree):
        for wedge in combinations(range(u), q):
            w = sum(shifts[i] for i in wedge)
            for m in compositions(n, degree - w):
                col = Counter()
                for i, (face, sign) in enumerate(boundary(wedge).items()):
                    for mon, c in equations[wedge[i]].items():
                        col[(face, plus(m, mon))] += sign * c
                yield col

    check(rank(columns(1, d)) == comb(n + d - 1, d), "missing forms")
    homology = Counter()
    for deg in range(total + 2):
        dims, ranks = [], []
        for q in range(u + 1):
            cols = list(columns(q, deg))
            dims.append(len(cols))
            ranks.append(rank(cols))
        ranks.append(0)
        for q, dim in enumerate(dims):
            h = dim - ranks[q] - ranks[q + 1]
            check(h >= 0, "complex")
            if h:
                check(deg <= d * q + excess(d, q), "excess bound")
                homology[(q, deg)] = h
    for (q, deg), dim in homology.items():
        check(dim == homology[(u - n - q, total - deg)], "duality")
    print("variables", n, "degrees", shifts, "nonzero pairs", len(homology))


def mixed_checks():
    koszul(2, 3, [{(2, 0): 1, (1, 1): -1}, {(0, 2): 1, (1, 1): 1},
                  {(3, 0): 1}, {(1, 2): 1}, {(1, 2): 1, (0, 3): -2}])
    koszul(3, 3, [{(2, 0, 0): 1}, {(0, 2, 0): 1}, {(0, 0, 2): 1},
                  {(1, 1, 1): 1}, {(2, 1, 0): 1}])
    for d in range(2, 6):
        koszul(2, d, [{m: 1} for m in compositions(2, d)])


def table_checks():
    for row in [(10, 8, 32, 28, 286), (100, 25, 302, 225, 176851),
                (1000, 77, 3002, 2077, 167668501),
                (10000, 245, 30002, 20245, 166766685001)]:
        t = row[0]
        l = excess(3, t)
        check(row == (t, l, 3 * t + 2, 2 * t + l, comb(t + 3, 3)), row)
    for d in range(2, 30):
        for p in range(1000):
            q = (1 + isqrt(1 + 4 * p * d * (d - 1))) // 2
            check(q * (q - 1) <= p * d * (d - 1) < q * (q + 1), (d, p))
            check(excess(d, p + 1) >= excess(d, p), (d, p))
    print("Table and 28000 integer threshold checks passed.")


if __name__ == '__main__':
    pack_checks()
    mixed_checks()
    table_checks()
