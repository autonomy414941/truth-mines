"""Independent central-difference reconstruction of the elliptic square certificate."""

import math
from fractions import Fraction as F
from itertools import product

N = 10_000
SQUASH = F(1, 2)
BASE = (F(0), F(0), F(1, 2), F(1, 2))
S = F(1, 40)
W = F(1, 100)


def vertices(p):
    cx, cy, dx, dy = p
    # c + i^j d; multiplying by i maps (dx, dy) to (-dy, dx)
    return [(cx + dx, cy + dy), (cx - dy, cy + dx),
            (cx - dx, cy - dy), (cx + dy, cy - dx)]


def radii(p, squash=SQUASH):
    # squared radius of each vertex after undoing diag(1, squash)
    return [x * x + (y / squash) ** 2 for x, y in vertices(p)]


def shift(h, t=1):
    return tuple(b + t * v for b, v in zip(BASE, h))


def jacobian(squash=SQUASH):
    # radii are quadratic in the parameters, so central differences are exact
    units = [tuple(F(int(i == m)) for i in range(4)) for m in range(4)]
    cols = [[(a - b) / 2 for a, b in zip(radii(shift(e), squash),
                                         radii(shift(e, -1), squash))]
            for e in units]
    return [list(row) for row in zip(*cols)]


def inverse(A):
    n = len(A)
    M = [list(row) + [F(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return None  # singular
        M[col], M[piv] = M[piv], M[col]
        p = M[col][col]
        M[col] = [v / p for v in M[col]]
        for r in range(n):
            f = M[r][col]
            if r != col and f != 0:
                M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    return [row[n:] for row in M]


def inf_norm(M):
    return max(sum(abs(v) for v in row) for row in M)


def matvec(A, h):
    return [sum(a * v for a, v in zip(row, h)) for row in A]


def remainder(A, h):
    # Q(h) = rho(base + h) - rho(base) - A h
    return [r - r0 - l for r, r0, l in zip(radii(shift(h)), radii(BASE), matvec(A, h))]


def corners(s):
    return list(product((-s, s), repeat=4))


def q_max(A, s):
    # Q_j(h) is rho of vertex j's displacement: a nonnegative convex quadratic
    # form in h, so its maximum over the box is attained at a corner
    return max(abs(q) for h in corners(s) for q in remainder(A, h))


def one_quadrant(j):
    # vertex coordinates are affine in h, so their extremes are at corners
    pts = [vertices(shift(h))[j] for h in corners(S)]
    return all(min(v) > 0 or max(v) < 0 for v in zip(*pts))


def window_ks(r0, n=N, w=W):
    lo, hi = math.floor(n * (r0 - w)) - 1, math.ceil(n * (r0 + w)) + 1
    return [k for k in range(lo, hi + 1) if abs(F(k, n) - r0) <= w]


def main():
    matrix = jacobian()
    inverted = inverse(matrix)
    if inverted is None or inverse(jacobian(F(1))) is not None:
        raise ValueError("elliptical or circular rank control failed")
    norm = inf_norm(inverted)
    largest = q_max(matrix, S)
    if norm != 1 or largest != F(1, 80):
        raise ValueError("wrong inverse norm or corner remainder")
    minimum_turns = math.ceil(1 / (S / norm - W - largest))
    if minimum_turns != 400 or norm * (W + F(1, 399) + largest) <= S:
        raise ValueError("incorrect inclusion budget")
    if not all(one_quadrant(j) for j in range(4)):
        raise ValueError("angular branch leaves its quadrant")
    counts = [len(window_ks(central)) for central in radii(BASE)]
    if counts != [201] * 4 or math.prod(counts) != 1_632_240_801:
        raise ValueError("incorrect number of integer vectors")
    print(f"PASS: independent square certificate with {math.prod(counts):,} labels")


if __name__ == "__main__":
    main()
