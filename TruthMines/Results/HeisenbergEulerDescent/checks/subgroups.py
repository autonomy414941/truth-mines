"""Exact finite checks of the subgroup / section distinction in Theorem 5."""

from itertools import product
from math import prod


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if v[j] % p == 0:
                continue
            if j not in pivots:
                c = pow(v[j], -1, p)
                pivots[j] = [x * c % p for x in v]
                break
            v = [(x - v[j] * y) % p for x, y in zip(v, pivots[j])]
    return len(pivots)


def quaternion_at_three():
    # The four linears are indexed by C2^2, the fifth coordinate by
    # the degree-2 character. For the cyclic subgroups of order four
    # compute the inductions using scalar products of restricted characters.
    chars = list(product(range(2), repeat=2))
    rows = []
    for a, b in chars[1:]:
        # Take the fourth root of unity to be i. Use Gaussian integer
        # pairs for the four powers, including the two order-four characters.
        powers = [(1, 0), (0, 1), (-1, 0), (0, -1)]
        restrictions = [[1, (-1)**(a*x+b*y), 1, (-1)**(a*x+b*y)] for x, y in chars]
        restrictions.append([2, 0, -2, 0])
        for k in range(4):
            def inner(r):
                re = sum(r[j] * powers[-j*k % 4][0] for j in range(4))
                im = sum(r[j] * powers[-j*k % 4][1] for j in range(4))
                assert im == 0 and re % 4 == 0
                return re // 4

            rows.append([inner(r) for r in restrictions])
    solutions = [v for v in product(range(2), repeat=5)
                 if all(sum(x*y for x, y in zip(v, row)) % 2 == 0 for row in rows)]
    assert solutions == [(0, 0, 0, 0, 0), (1, 1, 1, 1, 0)]
    assert rank(rows, 2) == 4
    # The quotient to C3 uses the first linear coordinate.
    assert rank(rows + [[1, 0, 0, 0, 0]], 2) == 5
    # Sym^2(Delta) * chi_{-4}, with alpha+beta=tau(7), alpha beta=7^11.
    tau, q11 = -16744, 7**11
    value = (1 + q11) * (1 + tau*tau - 2*q11 + q11**2)
    assert value % 3 == 2
    print("C3 x Q8: abelian subgroup kernel {0,(1,1,1,1,0)}, quotient to C3 detects it.")


def symmetric_three():
    # The split pair of linear signs determines the determinant modulo 3.
    good = set()
    for c in product(range(3), repeat=6):
        a = sum(c) % 3
        b = (sum(c[:3]) - sum(c[3:])) % 3
        # Reduced 2D permutation basis, rotations act trivially and
        # each reflection interchanges the two basis elements.
        d = (sum(c[:3])**2 - sum(c[3:])**2) % 3
        assert d == a*b % 3
        if d:
            good.add((a, b, d))
    assert good == {(a, b, a*b % 3) for a, b in product((1, 2), repeat=2)}
    print("S3 at 3: all 729 coefficient reductions checked, four of eight unit tuples allowed.")


def affine_plane(l, p):
    points = list(product(range(l), repeat=2))
    forms = [(1, a) for a in range(l)] + [(0, 1)]
    lines = [[int((u*x+v*y-c) % l == 0) for x, y in points]
             for u, v in forms for c in range(l)]
    nullity = l**2 - rank(lines, l)
    assert nullity == l*(l-1)//2
    low = [[pow(x, i, l) * pow(y, j, l) % l for x, y in points]
           for i, j in points if i+j <= l-2]
    assert len(low) == rank(low, l) == nullity
    assert all(sum(a*b for a, b in zip(row, line)) % l == 0 for row in low for line in lines)
    if l == 2:
        print("ell = 2: line matrix nullity 1")
        return
    assert all(p % a for a in range(2, p)) and (p-1) % l == 0
    roots = {pow(i, l, p) for i in range(1, p)}
    lam = next(i for i in range(1, p) if (1 - pow(i, l, p)) % p not in roots | {0})
    omega = next(i for i in range(2, p) if pow(i, l, p) == 1)
    exp = {pow(omega, i, p): i for i in range(l)}
    residues = [pow(1 - lam*pow(omega, j, p), 2*((p-1)//l), p) for j in range(l)]
    assert prod(residues) % p != 1
    row = [exp[v] for v in residues]
    shifts = [row[j:] + row[:j] for j in range(l)]
    assert rank(shifts, l) == l
    # Pairwise differences cancel the nonlinear determinant.
    differences = [[(a-b) % l for a, b in zip(t, row)] for t in shifts[1:]]
    lifts = [[d[(u*x+v*y) % l] for x, y in points] for d in differences for u, v in forms]
    assert rank(lifts, l) == nullity
    assert all(sum(a*b for a, b in zip(r, s)) % l == 0 for r in lifts for s in lines)
    print(f"ell = {l}, p = {p}: kernel and arithmetic span have dimension {nullity}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    quaternion_at_three()
    symmetric_three()
    for pair in [(2, 3), (3, 7), (3, 19), (5, 11), (7, 29), (11, 23), (13, 53)]:
        affine_plane(*pair)
