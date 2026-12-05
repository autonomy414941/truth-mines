"""Exact controls for the Apéry column, resampling and packing arguments."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd


def check(test, message):
    if not test:
        raise ValueError(message)


def dot(x, w):
    return sum(a * b for a, b in zip(x, w))


def simplex(dimension, height):
    if dimension == 0:
        yield ()
        return
    for first in range(height + 1):
        for tail in simplex(dimension - 1, height - first):
            yield (first,) + tail


def fibers(points, axis):
    groups = defaultdict(list)
    for point in points:
        key = point[:axis] + point[axis + 1:]
        groups[key].append(point)
    return groups.values()


def defect(points, weights):
    dimension = len(weights)
    size = len(points)
    beta = max(dot(p, weights) for p in points)
    mass = sum(dot(p, weights) for p in points)
    slack = 0
    for axis in range(dimension):
        for column in fibers(points, axis):
            check(min(p[axis] for p in column) == 0 and
                  max(p[axis] for p in column) + 1 == len(column), "fiber support")
            slack += len(column) * (beta - max(dot(p, weights) for p in column))
    check(slack == dimension * size * beta - (dimension + 1) * mass, "column identity")
    return beta, slack


def apery_from_membership(generators):
    """Determine the conductor by direct membership, recovering lex-first words."""
    m, *weights = generators
    dimension = len(weights)
    words = [(0,) * dimension]
    representatives = {0: words[0]}
    consecutive = 1
    value = 0
    while consecutive < m:
        value += 1
        candidates = []
        for axis, generator in enumerate(generators):
            if value < generator or words[value - generator] is None:
                continue
            candidate = list(words[value - generator])
            if axis:
                candidate[axis - 1] += 1
            candidates.append(tuple(candidate))
        if candidates:
            word = min(candidates)
            words.append(word)
            consecutive += 1
            representatives.setdefault(value % m, word)
        else:
            words.append(None)
            consecutive = 0
    conductor = value - m + 1
    check(len(representatives) == m, "complete residues")
    return set(representatives.values()), conductor, sum(w is not None for w in words[:conductor])


def check_semigroups():
    count = 0
    for m in range(3, 12):
        for d in range(2, min(m, 5)):
            for weights in combinations(range(m + 1, 2 * m), d):
                if gcd(m, *weights) != 1:
                    continue
                points, c, n = apery_from_membership((m,) + weights)
                check(len(points) == m, "Apéry word injectivity")
                beta, slack = defect(points, weights)
                check(beta == c + m - 1, "max Apéry weight")
                check(2 * (d + 1) * m * n ==
                      2 * (beta * m + slack) - (d + 1) * m * (m - 1), "density identity")
                if m > d + 1:
                    check(2 * slack >= beta, "finite relative defect")
                check(c + 1 <= (1 + Q(2 * c, m)) ** (d + 1), "factorization count")
                count += 1
    for a in range(7, 64, 4):
        points, _, _ = apery_from_membership((4, a, 2 * a - 1))
        check(defect(points, (a, 2 * a - 1)) == (2 * a, a + 3), "Yu family")
    for m in range(3, 9):
        for h in range(2, 5):
            generators = (m,) + tuple(h * m + j for j in range(1, m))
            _, c, n = apery_from_membership(generators)
            check(c == h * m and n == h, "maximal embedding equality")
    return count


def check_ideals():
    count = 0
    for width in range(2, 6):
        for heights in product(range(1, 6), repeat=width):
            if heights[0] < 2 or any(a < b for a, b in zip(heights, heights[1:])):
                continue
            points = {(i, j) for i, h in enumerate(heights) for j in range(h)}
            ordinary = points == set(simplex(2, max(map(sum, points))))
            for weights in product(range(1, 6), repeat=2):
                beta, slack = defect(points, weights)
                if not ordinary:
                    check(2 * slack >= beta, "two-dimensional downset bound")
                count += 1
    check(defect({(0, 0), (1, 0), (2, 0), (0, 1)}, (1, 2)) == (2, 1), "sharp half bound")
    for d in (1, 2, 3):
        for h in (1, 2, 3):
            points = set(simplex(d, h))
            check(defect(points, (1,) * d) == (h, 0), "ordinary simplex control")
    return count


def check_refresh():
    points = {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)}
    law = {point: Q(1, len(points)) for point in points}
    for axis in (0, 1, 0, 1):
        refreshed = {}
        for column in fibers(points, axis):
            probability = sum(law[p] for p in column) / len(column)
            refreshed.update(dict.fromkeys(column, probability))
        check(refreshed == law, "uniform conditional refresh")
        law = refreshed


def check_packing():
    for d in range(2, 33):
        gamma = Q(1, 128 * d * (d + 1))
        v = Q(1, 4 * (d + 1))
        r = v * gamma / 32
        t = 1 - Q(1, 16 * d)
        check((1 / gamma + 2) * 3 * r / (2 * v) < Q(1, 2), "coarse fiber")
        check(1 - t >= 5 * d * gamma, "reservoir")
        if d == 4:
            delta = min(1 / (2 * (1 + 1 / r) ** d), v, 2 * v * r,
                        gamma * (gamma ** 2 / 2) ** d / d)
            cutoff = (1 + 10 / delta) ** 5 - 1
            check(10 ** 167 <= cutoff < 10 ** 168, "five-generator conductor cutoff")
        check((t - 2 * d * gamma) ** d * comb(2 * d, d) > (2 * (1 + d * gamma)) ** d,
              "signed grid packing")
        for h in range(2, 18):
            count = comb(h + d - 1, d) + d * comb(h + d - 2, d - 1)
            check(count > comb(h + d, d), "finite simplex obstruction")
    for d in (2, 3):
        for h in (2, 3, 4):
            signed = [p for p in product(range(-1, h), repeat=d)
                      if sum(max(0, x) for x in p) <= h - 1 and
                      sum(max(0, -x) for x in p) <= 1]
            check(len(signed) == comb(h + d - 1, d) + d * comb(h + d - 2, d - 1),
                  "signed point enumeration")
            for x, y in combinations(signed, 2):
                diff = [a - b for a, b in zip(x, y)]
                check(sum(max(0, u) for u in diff) <= h and
                      sum(max(0, -u) for u in diff) <= h, "signed differences")


if __name__ == "__main__":
    count_s = check_semigroups()
    count_b = check_ideals()
    check_refresh()
    check_packing()
    print(f"PASS: {count_s} semigroups, {count_b} weighted ideals, equality and packing controls")
