"""Unimodular triangulations, local intersection ranks and cyclic covers."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def section_cells(n, k):
    """List the maximal cells by cumulative coordinates in the simplex of height n."""
    if k == 0:
        return
    for low in combinations_with_replacement(range(n), k-1):
        for order in permutations(range(k-1)):
            u = list(low)
            cell = [tuple(u)]
            for i in order:
                u[i] += 1
                if i+1 < k-1 and u[i] > u[i+1]:
                    break
                cell.append(tuple(u))
            else:
                yield tuple(cell)


def determinant(points):
    """Integral determinant of edge vectors, by the permutation formula."""
    dim = len(points)-1
    a = [tuple(y-x for x, y in zip(points[0], row)) for row in points[1:]]
    ans = 0
    for p in permutations(range(dim)):
        val = 1
        for i, j in enumerate(p):
            val *= a[i][j]
            if sum(x > j for x in p[:i]) % 2:
                val = -val
            if not val:
                break
        ans += val
    return ans


def barycentric(n, vertex):
    u = (0,) + vertex + (n,)
    return tuple(b-a for a, b in zip(u, u[1:]))


def fan(n, k):
    if k == 0:
        return [1]
    size = 0
    faces = [set() for _ in range(k+1)]
    boundary = Counter()
    for simplex in section_cells(n, k):
        assert abs(determinant(simplex)) == 1
        size += 1
        vertices = tuple(barycentric(n, p) for p in simplex)
        assert all(min(p) >= 0 and sum(p) == n for p in vertices)
        for j in range(1, k+1):
            for face in combinations(vertices, j):
                # The order of vertices agrees with cumulative coordinate sums.
                if all(any(v[i] for v in face) for i in range(k)):
                    faces[j].add(face)
                if j == k-1:
                    boundary[face] += 1
    assert size == n**(k-1)
    if k > 1:
        assert all(deg == (2 if f in faces[k-1] else 1)
                   for f, deg in boundary.items())
        assert sum(deg == 1 for deg in boundary.values()) == k * n**(k-2)
    return [sum((-1)**(k-j-a) * comb(k-j, a) * len(faces[j])
                for j in range(1, k-a+1)) for a in range(k+1)]


def compute(n, top):
    poly = []
    local = []
    for k in range(top+1):
        p = fan(n, k)
        poly.append(p)
        g = [sum((-1)**(k-j) * comb(k, j) * poly[j][a]
                 for j in range(a, k+1)) for a in range(k+1)]
        by_age, full = Counter(), Counter()
        for weight in product(range(n), repeat=k):
            age, residue = divmod(sum(weight), n)
            if residue:
                continue
            by_age[age] += 1
            if all(weight):
                full[age] += 1
        assert p == [by_age[j] for j in range(k+1)]
        assert g == [full[j] for j in range(k+1)]
        assert g == g[::-1]
        local.append(g)
    return local


def cover(n, d, m, local):
    ranks = [0]*(d+1)
    for k in range(1, d+1):
        for a, mult in enumerate(local[k]):
            for j in range(d-k+1):
                ranks[j+a] += comb(m, k) * mult
    assert ranks == ranks[::-1]
    # Ambient, exceptional and constant-letter primitive characters.
    expected = d+1 + sum(ranks) + (-1)**d * (n-1) * comb(m-2, d)
    # Euler characteristic on each stratum times the number of maximal cones.
    strata = n * (-1)**d * comb(m-2, d)
    for k in range(1, d+1):
        strata += comb(m, k)*n**(k-1)*(-1)**(d-k)*comb(m-k-2, d-k)
    assert expected == strata
    return ranks


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    tested = 0
    for n in range(2, 7):
        local = compute(n, 6)
        for d in range(1, 7):
            for j in range(1, 8):
                m = n*j
                if m < d+2:
                    continue
                ranks = cover(n, d, m, local)
                tested += 1
                if (n, d, m) == (6, 6, 12):
                    print("local", [g[1:-1] for g in local[2:]])
                    print("exceptional", ranks)
                    assert ranks == [0, 12364, 651299, 2078549, 651299, 12364, 0]
    print("checked", 35, "cones and", tested, "covers")


if __name__ == "__main__":
    main()
