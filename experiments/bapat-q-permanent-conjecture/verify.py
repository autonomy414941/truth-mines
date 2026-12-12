"""Exact Gaussian-integer certificate for the order-272 real q-permanent example."""

import sys
from fractions import Fraction
from math import comb, factorial, prod
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def mul(z, w):
    return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


def power(z, k):
    result = (1, 0)
    for _ in range(k):
        result = mul(result, z)
    return result


def norm(z):
    return z[0] ** 2 + z[1] ** 2


def fourth(a, b):
    return [mul((comb(4, j), 0), mul(power(a, 4 - j), power(b, j))) for j in range(5)]


def accumulate(out, line, factor):
    """Add line times a binary form. The index is the second exponent."""
    for k, (c, d) in enumerate(factor):
        for j, (x, y) in enumerate(line, k):
            u, v = out[j]
            out[j] = (u + c * x - d * y, v + c * y + d * x)


def product_mass(blocks, fact):
    # Plane k has degree 4k in (u,v), with rows indexed by the exponent
    # of v and columns by that of y. Conjugation swaps the two alphabets.
    planes = [[[(1, 0)]]]
    for t, (a, b) in enumerate(blocks, 1):
        form = fourth(a, b)
        dual = [(-x, y) for x, y in form]
        new = []
        for k in range(t // 2 + 1):
            height, width = 4 * k + 1, 4 * (t - k) + 1
            plane = [[(0, 0)] * width for _ in range(height)]
            if k:
                # Vertical convolution by -(conj(a) u + conj(b) v)^4.
                for r, (c, d) in enumerate(dual):
                    for i, row in enumerate(planes[k - 1], r):
                        dest = plane[i]
                        for j, (x, y) in enumerate(row):
                            u, v = dest[j]
                            dest[j] = (u + c * x - d * y, v + c * y + d * x)
            if 2 * k == t:
                # The missing horizontal contribution is the adjoint of
                # the vertical one, since t is even.
                plane = [[(x + y, z - w) for (x, z), (y, w) in zip(row, col)]
                         for row, col in zip(plane, zip(*plane))]
            else:
                for dest, row in zip(plane, planes[k]):
                    accumulate(dest, row, form)
            new.append(plane)
        planes = new

    mass = 0
    for k, plane in enumerate(planes):
        a, b = 4 * (len(blocks) - k), 4 * k
        weights = [fact[j] * fact[a - j] for j in range(a + 1)]
        value = sum(fact[i] * fact[b - i] * sum(norm(z) * w for z, w in zip(row, weights))
                    for i, row in enumerate(plane))
        mass += value if a == b else 2 * value
    return mass


def wedge_mass(blocks, fact):
    # Compute X Y G by weighting each pure coefficient by the sum of
    # 2i+1-n over the rows i that contributed Y (zero-based indices).
    p, g = [(1, 0)], [(0, 0)]
    for r, (a, b) in enumerate(blocks):
        h = 4 * (2 * r + 1 - len(blocks))
        form = fourth(a, b)
        weighted = [(h * j * x, h * j * y) for j, (x, y) in enumerate(form)]
        pg = [(0, 0)] * (len(p) + 4)
        gg = pg.copy()
        accumulate(pg, p, form)
        accumulate(gg, g, form)
        accumulate(gg, p, weighted)
        p, g = pg, gg
    n = len(g) - 1
    require(g[0] == g[n] == (0, 0), "the marked form must be divisible by XY")
    return sum(norm(g[j]) * fact[j - 1] * fact[n - 1 - j] for j in range(1, n))


def verify():
    require(sys.argv[1:] in ([], ["--masses"]), "usage: verify.py [--masses]")
    data = Path(__file__).with_name("rows.txt").read_text(encoding="ascii")
    rows = [tuple(map(int, line.split())) for line in data.splitlines()]
    require(len(rows) == 68 and all(len(row) == 4 for row in rows), "wrong input shape")
    blocks = [(row[:2], row[2:]) for row in rows]
    sizes = [norm(a) + norm(b) for a, b in blocks]
    require(min(sizes) > 0, "zero row")
    n = 4 * len(rows)
    pairs = comb(n, 2)
    fact = [factorial(i) for i in range(n + 1)]
    # The scaled rows in the Lean statement have a common factor of 8.
    # Each phase block contributes another scalar of squared modulus 4.
    scale = 64**n * 4**len(blocks)
    p = scale * product_mass(blocks, fact)
    w = scale * wedge_mass(blocks, fact)
    require(p > 0, "zero product norm")

    diagonal = [128 * size * d for size in sizes for d in (1, 2, 1, 2)]
    base, raised = prod(diagonal), prod(x + 1 for x in diagonal)
    inflation = Fraction(raised, base)
    require(2 * w > Fraction(1001, 1000) * pairs * p * inflation, "endpoint gap too small")

    # The coefficient comparison holds up to t = b/(1-b).
    b = Fraction(1, 50_000_000)
    require(Fraction(1001, 1000) * (1 - pairs * b / (1 - b)) > 1, "interval too wide")
    # Additional quantitative check on the two endpoints.
    lower = (1 - (pairs - 1) * b) * (1 - b + b * pairs * Fraction(1001, 1000))
    require(lower > Fraction(10_000_001, 10_000_000), "comparison failed")
    if sys.argv[1:] == ["--masses"]:
        print(p, w, base, raised, sep="\n")
        return
    print(f"Order {n}, floor(10^9 * 2W/(C P)) = {2 * 10**9 * w // (pairs * p)}")
    print(f"floor(10^9 * D) = {10**9 * raised // base}")
    print(f"floor(10^9 * 2W/(C P D)) = {2 * 10**9 * w * base // (pairs * p * raised)}")
    print(f"Verified strict decrease on [{1 - 2*b}, 1]")


if __name__ == "__main__":
    verify()
