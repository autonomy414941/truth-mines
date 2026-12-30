"""Check the exceptional rows of Zheng, 2612.05395v1, section 15.3.

The unchanged column sums and transformed congruences are finite arithmetic
inputs. This does not check the geometric or Hodge-theoretic implications.
"""

from itertools import product

R = (0, 1, 3)
S = (2, 7, 18)
ROWS = (
    ((0, 0, 3), (0, 2, 1), 1),
    ((0, 1, 1), (2, 0, 0), 3),
    ((0, 2, 0), (0, 1, 1), 2),
    ((3, 0, 1), (0, 0, 4), 1),
    ((4, 0, 0), (1, 3, 0), 1),
)


def transform(x, u, v):
    return tuple((u*i+v) % 23 for i in x)


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def verify():
    assert all(sum(x) == sum(y) and min(x+y) == 0 < max(x+y) and k > 0
               for x, y, k in ROWS)
    assert [dot(x, R)-dot(y, S) for x, y, k in ROWS] == [-23, 0, -23, -69, -23]
    checked = 0
    for u, v, swap in product(range(1, 23), range(23), (False, True)):
        r, s = transform(R, u, v), transform(S, u, v)
        order = (1, 0) if swap else (0, 1)
        r, s = ((r, s)[i] for i in order)
        assert not set(r).intersection(s) and (sum(r)-sum(s)) % 23 == 0
        totals = [0]*6
        for row in ROWS:
            x, y = (row[i] for i in order)
            assert (dot(x, r)-dot(y, s)) % 23 == 0
            for i, a in enumerate(x+y):
                totals[i] += a*row[2]
        assert totals == [7]*6
        assert max(totals) < sum(k for _, _, k in ROWS) == 8
        checked += 1
    print(checked, "affine and signed cases, row count 8, column sums 7")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    verify()
