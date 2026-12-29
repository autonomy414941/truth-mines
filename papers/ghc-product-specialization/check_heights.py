"""Enumerate exact small instances of the simultaneous heights in section 5.

No packages or floating point numbers. Each equation uses its own slots.
We check the entire common subdivision via the vertices of the dual complex.
Each simultaneous minimizing list is contained in one at a vertex, since
the Newton polytopes are full-dimensional and normal cones are pointed.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, prod


def check(condition, info):
    if not condition:
        raise ArithmeticError(info)


def heights(n, degrees):
    """Independent costs (binary place values), then the chain refinement."""
    answer = []
    shift = 0
    for d in degrees:
        costs = {}
        for labels in product(range(n + 1), repeat=d):
            u = tuple(labels.count(i) for i in range(1, n + 1))
            main = sum(1 << (shift + k * (n + 1) + j) for k, j in enumerate(labels))
            lower = -sum(i * j for i, j in combinations(labels, 2))
            if u not in costs or main < costs[u][0]:
                costs[u] = (main, lower)
        shift += (n + 1) * d
        check(len(costs) == comb(n + d, n), (n, d))
        answer.append([u + ((1 << 20) * h + v,) for u, (h, v) in costs.items()])
    return answer


def equations(points, k):
    """List k tied differences with a common anchor, or omit an untied slot."""
    if k == 0:
        return [(None, ())]
    return [(face[0], tuple(tuple(a - b for a, b in zip(p, face[0])) for p in face[1:]))
            for face in combinations(points, k + 1)]


def vertex(rows):
    """Homogeneous normal (w,1) scaled by the positive absolute determinant."""
    if len(rows) == 2:
        (a, b, c), (u, v, z) = rows
        num = (b*z - c*v, c*u - a*z, a*v - b*u)
    else:
        (a, b, c, d), (u, v, w, z), (p, q, r, s) = rows
        pq, pr, ps = u*q - v*p, u*r - w*p, u*s - z*p
        qr, qs, rs = v*r - w*q, v*s - z*q, w*s - z*r
        num = (-b*rs + c*qs - d*qr, a*rs - c*ps + d*pr,
               -a*qs + b*ps - d*pq, a*qr - b*pr + c*pq)
    if not num[-1]:
        return None
    return tuple(-i for i in num) if num[-1] < 0 else num


def score(point, normal):
    return sum(a*b for a, b in zip(point, normal))


def verify(n, degrees):
    """Check all vertices, mixed dimensions, lattice indices and cell counts."""
    polys = heights(n, degrees)
    counts = Counter()
    expected = {}
    for shape in product(range(n + 1), repeat=len(degrees)):
        if sum(shape) != n:
            continue
        expected[shape] = prod(d**k for d, k in zip(degrees, shape))
        choices = [equations(p, k) for p, k in zip(polys, shape)]
        for fs in product(*choices):
            rows = sum((ties for _, ties in fs), ())
            normal = vertex(rows)
            if normal is None:
                continue
            good = True
            for poly, (anchor, ties) in zip(polys, fs):
                if not ties:
                    continue
                v = score(anchor, normal)
                if any(score(pt, normal) < v for pt in poly):
                    good = False
                    break
            if not good:
                continue
            for poly, k in zip(polys, shape):
                vs = [score(pt, normal) for pt in poly]
                check(vs.count(min(vs)) == k + 1, (poly, shape, normal))
            check(normal[-1] == 1, (shape, normal))
            counts[shape] += 1
    check(dict(counts) == expected, (counts, expected))
    print("ambient dimension", n, "degrees", degrees,
          "vertices", sum(counts.values()), "all lattice indices one")


if __name__ == "__main__":
    for dim, multi in [(2, (2, 4)), (2, (3, 5)), (3, (3,)), (3, (2, 3)),
                       (3, (2, 2, 2))]:
        verify(dim, multi)
