"""Exact sanity checks of the covariance lemma for discrete Gaussian penalties."""

from itertools import product
from math import prod


def check():
    count = strict = 0
    for h, seed in product(range(2, 6), range(1, 19)):
        points = [tuple(((seed + i + 2 * j) ** 3 + i * (j + 3)) % 9 - 4
                        for j in range(2)) for i in range(4)]
        masses = [1 + ((seed + 2 * i) ** 2) % 7 for i in range(4)]
        linear = (seed % 5 - 2, seed % 7 - 3)
        entries = []
        for inds in product(range(4), repeat=h):
            total = tuple(sum(points[i][j] for i in inds) for j in range(2))
            sq = sum(t * t for t in total)
            u = sum(t * t for i in inds for t in points[i])
            exp = sum(a * b for a, b in zip(linear, total)) - (1 + seed % 2) * sq
            entries.append((exp, prod(masses[i] for i in inds), total, sq, u))
        shift = min(e[0] for e in entries)
        z = s2 = usq = 0
        mean = [0, 0]
        for exp, mass, total, sq, u in entries:
            w = mass << (exp - shift)
            z += w
            s2 += w * sq
            usq += w * u
            for j, t in enumerate(total):
                mean[j] += w * t
        # E[||S||^2 - U] <= (1 - 1/h) ||E[S]||^2.
        left = h * (s2 - usq) * z
        right = (h - 1) * sum(t * t for t in mean)
        if left > right:
            raise ValueError(("posterior covariance", h, seed))
        strict += left < right
        count += 1
    print(f"{count} exact posterior covariance cases ({strict} strict)")


if __name__ == "__main__":
    check()
