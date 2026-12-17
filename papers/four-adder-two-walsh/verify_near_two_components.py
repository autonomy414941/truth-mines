"""Exact finite sanity checks for two components, not verification of the theorem."""

from itertools import product
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def column_numerator(h, k, j):
    return sum((-1) ** s * choose(k, s) * choose(h - k, j - s)
               for s in range(j + 1))


def check():
    moments = overlaps = 0
    for h in range(4, 31):
        normalization = comb(2 * h, h)
        for j in range(h + 1):
            b = sum(comb(h, k) ** 2 * column_numerator(h, k, j)
                    for k in range(h + 1))
            d = sum(comb(h, k) ** 2 * column_numerator(h, k, j) * (h - 2 * k)
                    for k in range(h + 1))
            b_bridge = 0 if j % 2 else (-1) ** (j // 2) * comb(h, j // 2)
            d_bridge = 0 if not j % 2 else -(-1) ** ((j + 1) // 2) * comb(h, (j + 1) // 2)
            if b * comb(2 * h, j) != b_bridge * normalization * comb(h, j):
                raise ValueError(("moment", h, j))
            if d * comb(2 * h, j + 1) != d_bridge * normalization * comb(h, j) * h:
                raise ValueError(("marked moment", h, j))
            if j >= 4 and j % 2 == 0 and abs(b) * (2 * h - 1) >= normalization * comb(h, j):
                raise ValueError(("higher moment gap", h, j))
            if j >= 3 and j % 2 == 1 and abs(d) * (2 * h - 1) >= normalization * comb(h, j) * h:
                raise ValueError(("higher marked moment gap", h, j))
            moments += 1
    for a, b, c, d in product(range(1, 16), repeat=4):
        e = a ^ b ^ c ^ d
        if not e:
            continue
        high = sum(sum((mask >> j) & 1 for mask in (a, b, c, d, e)) >= 4
                   for j in range(4))
        union = (a | b | c | d | e).bit_count()
        if 2 * (union + high) - a.bit_count() - b.bit_count() < c.bit_count():
            raise ValueError(("covers", a, b, c, d, e))
        overlaps += 1
    print(f"{moments} bridge/conditional moment pairs; {overlaps} overlap instances")


if __name__ == "__main__":
    check()
