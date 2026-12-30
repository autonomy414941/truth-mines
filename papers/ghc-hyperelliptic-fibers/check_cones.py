"""Exact cone and interlacing verification for the hyperelliptic product maps.

The coordinates represent a signed circular list (x,-x) of length n = 2*r.
On the cone where the sum of the first r jumps is maximal, we verify
a unimodular covering by generators supplied by finite local systems.
Only the standard library is needed.
"""

from functools import lru_cache
from math import gcd


def require(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def units(n):
    return [i for i in range(1, n) if gcd(i, n) == 1]


def rows(n):
    r = n // 2
    subsets = set()
    for u in units(n):
        for a in range(n):
            arc = [(u * i + a) % n for i in range(r)]
            require(len({j % r for j in arc}) == r)
            subsets.add(tuple(sorted(j - r for j in arc if j >= r)))
    subsets.remove(())
    return sorted(subsets, key=lambda x: (len(x), x))


def value(d, row):
    return sum(d[i] for i in row)


def primitive(v):
    h = gcd(*v)
    require(h > 0)
    return tuple(a // h for a in v)


def extreme(n):
    # Start with the simplicial cone of nonnegative prefix sums.
    r = n // 2
    imposed = [tuple(range(i)) for i in range(1, r + 1)]
    rays = [tuple(int(i == j) - int(i == j + 1) for i in range(r))
            for j in range(r)]
    tests = rows(n)
    require(set(imposed) <= set(tests))
    for w in tests:
        if w in imposed:
            continue
        signs = {d: value(d, w) for d in rays}
        tight = {d: {s for s in imposed if not value(d, s)} for d in rays}
        new = {d for d in rays if signs[d] >= 0}
        for x in rays:
            if signs[x] <= 0:
                continue
            for y in rays:
                if signs[y] >= 0:
                    continue
                joint = tight[x] & tight[y]
                # A two-face has just its two extreme rays.
                if any(joint <= tight[z] for z in rays if z not in (x, y)):
                    continue
                v = tuple(signs[x] * b - signs[y] * a for a, b in zip(x, y))
                new.add(primitive(v))
        rays = sorted(new)
        imposed.append(w)
    require(all(value(x, w) >= 0 for x in rays for w in tests))
    return tuple(sorted(rays, key=lambda x: (sum(x), x)))


@lru_cache(None)
def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1) ** j * v * determinant(tuple(row[:j] + row[j + 1:]
                                                  for row in matrix[1:]))
               for j, v in enumerate(matrix[0]) if v)


def simplices(n, rays):
    tests = rows(n)

    @lru_cache(None)
    def pull(face):
        if not face:
            return {()}
        a = face[0]
        sections = {tuple(x for x in face if not value(x, row))
                    for row in tests if value(a, row)}
        facets = [s for s in sections if not any(set(s) < set(t) for t in sections)]
        require(facets)
        return {(a,) + t for f in facets for t in pull(f)}

    return pull(rays)


def affine(d, u, v):
    return tuple(d[(u * i + v) % len(d)] for i in range(len(d)))


def block(m, plus, minus):
    require(len(set(plus + minus)) == len(plus + minus))
    require(len(plus) == len(minus) > 0)
    require(all(0 <= i < m for i in plus + minus))
    return tuple(int(i in plus) - int(i in minus) for i in range(m))


def theta(d):
    return -sum(i * a for i, a in enumerate(d)) % len(d)


def interlacing(d):
    for u in units(len(d)):
        x = [a for a in affine(d, u, 0) if a]
        require(x and all(abs(a) == 1 for a in x))
        require(all(a + b == 0 for a, b in zip(x, x[1:] + x[:1])))
    require(theta(d))


def verify_ray(x):
    d = x + tuple(-a for a in x)
    n = len(d)
    if sum(x) == 1:
        interlacing(d)
        require(theta(d) == n // 2)
        return
    require(sum(x) == 2 and n in (12, 14))
    if n == 12:
        a = block(12, [1, 4], [3, 6])
        b = block(12, [0, 9], [7, 10])
    else:
        a = block(28, [0, 4, 12], [3, 10, 17])
        b = block(28, [3, 17, 24], [14, 18, 26])
    m = len(a)
    interlacing(a)
    interlacing(b)
    require((theta(a) + theta(b)) % m == 0)
    pair = tuple(s + t for s, t in zip(a, b))
    step = m // n
    require(all(pair[i] == 0 for i in range(m) if i % step))
    require(any(pair[::step] == affine(d, u, v) for u in units(n) for v in range(n)))


def run(n):
    rays = extreme(n)
    for x in rays:
        verify_ray(x)
    cones = simplices(n, rays)
    require(cones)
    for matrix in cones:
        require(len(matrix) == n // 2 and abs(determinant(matrix)) == 1)
    print(n, len(rows(n)), sum(sum(x) == 1 for x in rays),
          sum(sum(x) == 2 for x in rays), len(cones))


if __name__ == "__main__":
    print("n, nonempty subsets, length-one rays, length-two rays, unimodular cones")
    for n in range(2, 15, 2):
        run(n)
