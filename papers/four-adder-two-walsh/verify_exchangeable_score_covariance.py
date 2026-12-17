"""Exact finite sanity checks of the conditioned log-concave covariance step."""

from itertools import product
from math import comb, prod


def check():
    nchecked = 0
    for h, n in product(range(2, 6), range(2, 6)):
        masses = [comb(n, k) ** 2 for k in range(n + 1)]
        sums = [[0, 0, 0, 0] for _ in range(h * n + 1)]
        for xs in product(range(n + 1), repeat=h):
            w = prod(masses[x] for x in xs)
            row = sums[sum(xs)]
            a, b = -xs[0] ** 2, -xs[1] ** 2
            row[0] += w
            row[1] += w * a
            row[2] += w * b
            row[3] += w * a * b
        for total, (weight, a, b, ab) in enumerate(sums):
            if ab * weight > a * b:
                raise ValueError(("positive posterior covariance", h, n, total))
            nchecked += 1
    print(f"{nchecked} exact conditional-score covariance checks")


if __name__ == "__main__":
    check()
