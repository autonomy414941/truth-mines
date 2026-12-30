"""Exact elimination of the infinite families for the rank-three calculation.

The 29 primitive rows are those of Iglesias Valiño and Santos,
The complete classification of empty lattice 4-simplices, Table 1.
Run check_small.cpp separately for prime volumes at most 419.
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import gcd

TABLE = [
    (9, 1, -2, -3, -5), (9, 2, -1, -4, -6), (12, 3, -4, -5, -6), (12, 2, -3, -4, -7),
    (9, 4, -2, -3, -8), (12, 1, -2, -3, -8), (12, 3, -1, -6, -8), (15, 4, -5, -6, -8),
    (12, 2, -1, -4, -9), (10, 6, -2, -5, -9), (15, 1, -2, -5, -9), (12, 5, -3, -4, -10),
    (15, 2, -3, -4, -10), (6, 4, 3, -1, -12), (7, 5, 3, -1, -14), (9, 7, 1, -3, -14),
    (15, 7, -3, -5, -14), (8, 5, 3, -1, -15), (10, 6, 1, -2, -15), (12, 5, 2, -4, -15),
    (9, 6, 4, -1, -18), (9, 6, 5, -2, -18), (12, 9, 1, -4, -18), (10, 7, 4, -1, -20),
    (10, 8, 3, -1, -20), (10, 9, 4, -3, -20), (12, 10, 1, -3, -20), (12, 8, 5, -1, -24),
    (15, 10, 6, -1, -30)]


def require(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def splits(q):
    """Choose the two other positive labels, after setting the first to 0."""
    for i, j in combinations(range(5), 2):
        yield (0, q[i], q[j]) + tuple(-x for k, x in enumerate(q) if k not in (i, j))


def quintuples(z):
    for t in (z, z[3:] + z[:3]):
        for i, x in enumerate(t[:3]):
            yield tuple(r - x for k, r in enumerate(t[:3]) if k != i) + tuple(
                x - s for s in t[3:])


def doubled(z):
    return any(sorted(sum(t[:3]) - 2 * r for r in t[:3]) == sorted(t[3:])
               for t in (z, z[3:] + z[:3]))


def normalize(z):
    require(sum(z[:3]) == sum(z[3:]), z)
    if len(set(z)) < 6 or doubled(z):
        return None
    g = gcd(*(x - z[0] for x in z))
    require(0 < g < 420)
    return min(tuple(sorted((x - k) * u // g for x in t[:3]) +
                     sorted((x - k) * u // g for x in t[3:]))
               for t in (z, z[3:] + z[:3])
               for k, u in [(min(z), 1), (max(z), -1)])


def equations(q):
    """Each tuple yielded is a conjunction of linear equations."""
    for x, y in combinations(q, 2):
        yield (x + y,)
    for x, y, v, w, _ in permutations(q):
        yield (2 * x + y, 2 * v + w)


def line_cases():
    # Write the two-parameter row as a*(1,-2,0,0,1) + b*(0,0,1,-2,1).
    lines = zip(splits((1, -2, 0, 0, 1)), splits((0, 0, 1, -2, 1)))
    identities = 0
    for u, v in lines:
        # Encoding pairs in base 1000 is injective on all coefficients here.
        z = tuple(a + 1000 * b for a, b in zip(u, v))
        if doubled(z):
            identities += 1
            continue
        restrictions = []
        for q1, q2 in zip(quintuples(u), quintuples(v)):
            slopes = set()
            for row1, row2 in zip(equations(q1), equations(q2)):
                if not any(row1 + row2):
                    break  # A whole option holds identically at this vertex.
                i, j = next((i, j) for i, j in zip(row1, row2) if i or j)
                require(max(abs(i), abs(j)) <= 12)
                g = gcd(i, j)
                if i < 0 or (i == 0 and j < 0):
                    g = -g
                slopes.add((i // g, j // g))
            else:
                restrictions.append(slopes)
        require(restrictions, u, v)
        # Any usable vertex suffices. Keep all slopes there, even if the
        # second equation or the other vertices would remove some of them.
        for i, j in min(restrictions, key=len):
            yield tuple(j * a - i * b for a, b in zip(u, v))
    require(identities == 1)


def witness(z):
    # All possible discontinuities in the sums of fractional parts.
    cuts = sorted({Fraction(k, abs(x - y)) for x, y in combinations(z, 2)
                   for k in range(abs(x - y) + 1)})
    largest = Fraction(0)
    for left, right in zip(cuts, cuts[1:]):
        t = (left + right) / 2
        if any(sum(t * i % 1 for i in q) < 2 for q in quintuples(z)):
            largest = max(largest, right - left)
    return largest


def verify(rows, expected, width):
    cases = {normalize(v) for v in rows} - {None}
    require(len(cases) == expected)
    least = min(witness(z) for z in cases)
    require(least == width and least > Fraction(1, 419))
    print(len(cases), "integral configurations, minimum interval", least)


if __name__ == "__main__":
    require(len(TABLE) == 29 and all(sum(row) == 0 for row in TABLE))
    verify(line_cases(), 26, Fraction(1, 84))
    verify((z for q in TABLE for z in splits(q)), 286, Fraction(1, 105))
