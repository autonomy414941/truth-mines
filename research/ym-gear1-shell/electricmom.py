"""Finite checks for the open-connector to closed-pair moment inequality.
No numerical eigensolver is used. Integer spectral parameters model both
zero eigenvalues and noncommuting eigenbases of different dimensions.
"""

from fractions import Fraction as Q
from itertools import product


def require(ok):
    if not ok:
        raise ArithmeticError


def shift(t, k, h, j, m):
    # j has orthonormal columns. The unused part of k and zero t can only
    # increase the contribution from the closed transfer at length h.
    z = sum(u**h for u in t)
    s = sum(a ** (h - m) * c**m * j[i][l] ** 2 for i, c in enumerate(k) for l, a in enumerate(t))
    return Q(s, z)


def examples():
    # A rational reflection applied to the first three basis vectors.
    n = 0
    for u in [(1, 1, 1, 1, 1), (1, 2, 3, 4, 5), (1, 3, -2, 0, 5)]:
        j = [
            [int(a == b) - Q(2 * x * u[b], sum(w * w for w in u)) for b in range(3)]
            for a, x in enumerate(u)
        ]
        for a, b in product(range(3), repeat=2):
            require(sum(row[a] * row[b] for row in j) == int(a == b))
        for t in [(7, 5, 0), (7, 7, 1), (9, 5, 3)]:
            for k in [(7, 5, 1, 0, 0), (6, 2, 1, 2, 6), (0, 2, 0, 1, 1)]:
                for h in range(4, 23, 2):
                    for r in range(1, h):
                        x = shift(t, k, h, j, r)
                        y = Q(sum(b**h for b in k), sum(a**h for a in t))
                        require(y**r >= x**h)
                        n += 1
    print("closed/open moment comparisons", n)


def quaternion():
    def mul(a, b):
        r, x, y, z = a
        s, u, v, w = b
        return (
            r * s - x * u - y * v - z * w,
            r * u + s * x + y * w - z * v,
            r * v + s * y + z * u - x * w,
            r * w + s * z + x * v - y * u,
        )

    for a, b in product([(3, 4, 0, 0), (-1, 4, 4, 4), (1, 2, 2, -4)], repeat=2):
        z = (b[0], -b[1], -b[2], -b[3])
        s = sum(mul(mul(a, [int(i == j) for j in range(4)]), z)[i] for i in range(4))
        require(s == 4 * a[0] * b[0])
    print("real SU(2) bimodule trace passed")


def constants():
    require(9 * 2**33 <= 2**37)
    require(Q(4 + 2**38, 2**40) < Q(1, 2))
    require(Q(4 * 2**19, 2**28) <= Q(1, 16))
    require(4 * 3 * 9 * Q(2**34, 2**56) < Q(1, 2))
    for d in (4, 5):
        for N in (4, 6, 8, 10):
            for b in (4, 16, 64):
                m = N ** (d - 2)
                for v in (2, 4):
                    # Direct count by subsets of the edges of a line.
                    z = sum((Q(v, b) ** sum(t)) for t in product((0, 1), repeat=N) if sum(t) > 0)
                    require(Q(z, m) == ((1 + Q(v, b)) ** N - 1) / m)
    print("powers and subset count passed")


if __name__ == "__main__":
    examples()
    quaternion()
    constants()
