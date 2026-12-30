"""Finite checks for the integral row (3,sigma-1) and norm image.

Reduce integral solutions via their y coordinate. At finite precision,
solving only the reduced equation can add spurious x coordinates.
"""

from itertools import product


def solve(y):
    d = len(y)
    r = [y[i]-y[i-1] for i in range(d)]
    if any(u % 3 for u in r):
        return None
    return [u//3 for u in r]


def check_reductions():
    for j, b in [(1, 1), (1, 2), (1, 3), (2, 1)]:
        d, m = 3**j, 3**b
        images, n = set(), 0
        for y in product(range(m), repeat=d):
            x = solve(y)
            assert (x is not None) == (len({u % 3 for u in y}) == 1)
            if x is None:
                continue
            assert all(3*x[i]+y[i-1]-y[i] == 0 for i in range(d))
            assert sum(x) == 0
            n += 1
            images.add(sum(y) % m)
        assert n == 3*(m//3)**d
        assert images == set(range(0, m, 3))
        print("order", d, "modulus", m, "liftable y", n, "norm images", len(images))


def basis(d):
    # Columns 3*e_0, ..., 3*e_(d-2), N, with determinant 3^(d-1).
    for j in range(d-1):
        yield [3*int(i == j) for i in range(d)]
    yield [1]*d


def check_bidouble():
    for d in (3, 9, 27, 81, 243):
        # Under the coordinate dot product (coefficient of the identity
        # in a product with involution), the dual basis is
        # (e_i-e_last)/3, e_last. Check the whole pairing scaled by 3.
        for j, y in enumerate(basis(d)):
            assert solve(y) is not None
            row = [t-y[-1] for t in y[:-1]]+[3*y[-1]]
            assert row == [3*int(i == j) for i in range(d)]
            assert sum(y) % 3 == 0
            if d >= 9:
                e = d//3
                down = [sum(y[i::e]) for i in range(e)]
                assert solve(down) is not None
                assert solve(down) == [sum(solve(y)[i::e]) for i in range(e)]
        assert sum(next(basis(d))) == 3
    print("dual bases and interlayer projections through order 243 checked")


if __name__ == "__main__":
    check_reductions()
    check_bidouble()
