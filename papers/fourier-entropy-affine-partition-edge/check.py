"""Exact finite sanity checks for the accompanying affine partition argument."""
from fractions import Fraction
from math import comb
from random import Random


def require(condition):
    if not condition:
        raise ValueError("finite check failed")


def check_flow():
    tests = 0
    for n in range(1, 402, 2):
        m = n // 2
        influence = Fraction(2 * comb(n, m) * (n - m), 1 << n)
        row = [0] * (n + 1)
        acc = 0
        for j in range(n):
            acc += comb(n, j)
            row[j] = influence * min(acc, (1 << n) - acc)
            tests += 1
            require(0 <= row[j] <= comb(n, j) * (n - j))
        for j in range(n + 1):
            prev = row[j - 1] if j else 0
            require(prev - row[j] == (2 * (j > m) - 1) * influence * comb(n, j))
            tests += 1
    return tests


def check_characteristic():
    rng = Random(18723)
    tests = 0
    for n in range(3, 16, 2):
        for d in range(n // 2 + 1):
            m = n - d
            for _ in range(25):
                rows = [rng.randrange(1 << m) for _ in range(d)]
                offset = rng.randrange(1 << d)
                histogram = [0] * 4
                for x in range(1 << m):
                    count = x.bit_count()
                    for j, row in enumerate(rows):
                        count += ((row & x).bit_count() ^ (offset >> j)) & 1
                    histogram[count % 4] += 1
                re = histogram[0] - histogram[2]
                im = histogram[1] - histogram[3]
                # At t=pi/4 the squared bound is 2^(-(m-d)).
                require(re * re + im * im <= 1 << (m + d))
                tests += 1
    return tests


def check_partitions():
    n = 3
    cells = {}
    for mask in range(1, 1 << (1 << n)):
        points = [x for x in range(1 << n) if (mask >> x) & 1]
        if any((x ^ y ^ points[0]) not in points for x in points for y in points):
            continue
        m = len(points).bit_length() - 1
        info = next(bits for bits in range(1 << n)
                    if bits.bit_count() == m and len({x & bits for x in points}) == len(points))
        dependent = ((1 << n) - 1) ^ info
        b2 = sum((dependent.bit_count() - 2 * (x & dependent).bit_count()) ** 2
                 for x in points)
        cells[mask] = (b2, len(points) * (n - m))

    def rec(mask, b2, d):
        if not mask:
            require(b2 <= 3 * d)
            return 1
        return sum(rec(mask ^ cell, b2 + c0, d + c1)
                   for cell, (c0, c1) in cells.items()
                   if cell & mask == cell and cell & (mask & -mask))

    return rec((1 << (1 << n)) - 1, 0, 0)


if __name__ == "__main__":
    print("flow, affine characteristic, partitions:",
          check_flow(), check_characteristic(), check_partitions())
