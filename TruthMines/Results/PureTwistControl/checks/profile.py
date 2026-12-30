"""Exact checks for mixed minors, Taylor lengths and disk counts.

No conjectural input or numerical p-adic logarithms.  Only Python's standard
library is used.  The random integral changes of basis have a fixed seed.
"""

from itertools import combinations, product
from math import factorial
from random import Random


def vp(x, p=3):
    if not x:
        return float("inf")
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def determinant(matrix):
    if not matrix:
        return 1
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in matrix[1:]])
               for j, x in enumerate(matrix[0]) if x)


def minors(rows, columns, size):
    return [(i, j) for i in combinations(rows, size)
            for j in combinations(columns, size)]


def selected(M, r, c):
    return [[M[i][j] for j in c] for i in r]


def rank(M, rows, cols):
    for s in range(min(len(rows), len(cols)), -1, -1):
        if any(determinant(selected(M, r, c)) for r, c in minors(rows, cols, s)):
            return s
    raise AssertionError


def mixed(M, top, left):
    T, L = range(top), range(left)
    B, R = range(top, len(M)), range(left, len(M[0]))
    a, d = rank(M, T, L), rank(M, B, R)
    sums = []
    for j in range(1+min(len(B)-d, len(L)-a)):
        values = (vp(determinant(selected(M, tr+br, lc+rc)))
                  for tr in combinations(T, a) for br in combinations(B, d+j)
                  for lc in combinations(L, a+j) for rc in combinations(R, d))
        w = min(values)
        if w == float("inf"):
            break
        sums.append(w)
    return a, d, [b-a for a, b in zip(sums, sums[1:])]


def rowmix(M, rows, rng):
    if len(rows) < 2:
        return
    for _ in range(3*len(rows)):
        i, j = rng.sample(list(rows), 2)
        t = rng.choice([-6, -2, -1, 1, 3, 4])
        M[i] = [x+t*y for x, y in zip(M[i], M[j])]
        M[i], M[j] = M[j], M[i]


def colmix(M, cols, rng):
    transposed = list(map(list, zip(*M)))
    rowmix(transposed, cols, rng)
    M[:] = list(map(list, zip(*transposed)))


def test_mixed():
    rng = Random(238771)
    count = 0
    for a, d in product(range(3), repeat=2):
        for k in range(1+min(4-a, 4-d)):
            for _ in range(6):
                M = [[0]*6 for _ in range(6)]
                for i in range(a):
                    M[i][i] = 3**rng.randrange(1, 7)
                for i in range(d):
                    M[2+i][4+i] = 3**rng.randrange(1, 7)
                for i, j in product(range(4), repeat=2):
                    if i < d or j < a:
                        M[2+i][j] = rng.randrange(-20, 21)
                expected = [rng.randrange(9) for _ in range(k)]
                for i, v in enumerate(expected):
                    M[2+d+i][a+i] = 3**v
                for rows in (range(2), range(2, 6)):
                    rowmix(M, rows, rng)
                for cols in (range(4), range(4, 6)):
                    colmix(M, cols, rng)
                assert mixed(M, 2, 4) == (a, d, sorted(expected))
                count += 1
    print(count, "mixed block matrices after independent integral basis changes")


def brute_saturated(A, B, C, a):
    # One equation and one coboundary column in dimension 3.
    # Divide the common p-powers before reduction.  The resulting
    # kernel and quotient are direct summands at every precision.
    p = 3
    m = p**a

    def primitive(w):
        k = min(map(vp, w))
        return w if k == float("inf") else [x//(p**k) for x in w]

    row, col = primitive(A), primitive(B)
    vals = set()
    for v in product(range(m), repeat=3):
        if sum(x*y for x, y in zip(row, v)) % m:
            continue
        image = tuple(sum(x*y for x, y in zip(r, v)) % m for r in C)
        vals.add(image)
    cosets = {tuple((t*x+y) % m for x, y in zip(col, vec))
              for t in range(m) for vec in vals}
    return len(cosets)//(m if any(col) else 1)


def test_orders():
    for a in (1, 2, 3):
        for x in (0, 1, 3, -6, 9, 27):
            A = [9*x, -18*x, 0]
            B = [27*x, 27*x, 0]
            C = [[1, 0, 0], [1, x, 0], [0, 0, 3*x**3]]
            M = [A+[0]]+[r+[t] for r, t in zip(C, B)]
            alpha, eta, exps = mixed(M, 1, 3)
            if x:
                assert (alpha, eta) == (1, 1)
                assert exps == [vp(x), 1+3*vp(x)]
            else:
                assert (alpha, eta, exps) == (0, 0, [0])
            assert brute_saturated(A, B, C, a) == 3**sum(max(0, a-i) for i in exps)
    print("rank jump at zero, punctured slopes 1 and 3, saturated enumeration")


def newton_length(points, p, a):
    # Independent modular matrix reduction, using monomials.
    m = p**a
    rows = [[pow(x, j, m) for j in range(a)] for x in points]
    length = 0
    while rows and rows[0]:
        v, i, j = min((vp(x, p), i, j) for i, r in enumerate(rows)
                      for j, x in enumerate(r))
        if v >= a:
            break
        length += a-v
        pivot = rows.pop(i)
        u = pow(pivot[j]//p**v, -1, m)
        pivot = [u*x % m for x in pivot]
        rows = [[(x-y*(r[j]//p**v)) % m for l, (x, y) in enumerate(zip(r, pivot))
                 if l != j] for r in rows]
    return length


def optimum(disks, p, a):
    costs = [[0] for _ in disks]
    for i, (_, b) in enumerate(disks):
        for t in range(a):
            costs[i].append(costs[i][-1]+b*t+vp(factorial(t), p))
    cross = {(i, j): vp(disks[i][0]-disks[j][0], p)
             for i, j in combinations(range(len(disks)), 2)}
    assert all(v < min(disks[i][1], disks[j][1]) for (i, j), v in cross.items())
    return max(a*sum(k)-sum(costs[i][n] for i, n in enumerate(k))
               -sum(c*k[i]*k[j] for (i, j), c in cross.items())
               for k in product(range(a+1), repeat=len(disks)))


def test_disks():
    count = 0
    for p in (3, 5, 7):
        for disks in ([(0, 1)], [(0, 3), (p, 2)],
                      [(0, 4), (p**2, 3), (p, 2), (2*p, 3)]):
            for a in range(1, 13):
                points = [c+p**b*j for c, b in disks for j in range(a)]
                assert newton_length(points, p, a) == optimum(disks, p, a)
                count += 1
    print(count, "direct Vandermonde images versus the disk maximum")


def test_jets():
    # Multiplication by a matrix over Q[t]/t^s is an ordinary block
    # Toeplitz matrix.  Compare exact nullities with truncated orders.
    # M = [[t^2, t^2], [t^3, t^3+t^5]] has orders (2,5).
    def rational_rank(matrix):
        rows = [row[:] for row in matrix]
        r = 0
        for j in range(len(matrix[0])):
            i = next((i for i in range(r, len(rows)) if rows[i][j]), None)
            if i is None:
                continue
            rows[r], rows[i] = rows[i], rows[r]
            for i in range(r+1, len(rows)):
                x, y = rows[r][j], rows[i][j]
                rows[i] = [x*a-y*b for a, b in zip(rows[i], rows[r])]
            r += 1
        return r

    for s in range(1, 11):
        M = [[0]*(2*s) for _ in range(2*s)]
        for i in range(s):
            for k, row, col in ((2, 0, 0), (2, 0, 1), (3, 1, 0), (3, 1, 1), (5, 1, 1)):
                if i+k < s:
                    M[(i+k)*2+row][2*i+col] += 1
        assert 2*s-rational_rank(M) == min(2, s)+min(5, s)
    print("ten Taylor truncations at orders (2,5)")


if __name__ == "__main__":
    test_mixed()
    test_orders()
    test_disks()
    test_jets()
