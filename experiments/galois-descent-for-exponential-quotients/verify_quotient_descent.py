"""Exhaust all row spaces in a quadratic finite-field model of joint differential ranks."""

from fractions import Fraction
from itertools import combinations, product


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def mul(a, b):
    value = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return value ^ 7 if value & 4 else value


def reduce_rows(rows):
    rows = [list(row) for row in rows]
    pivot = 0
    for col in range(len(rows[0]) if rows else 0):
        eligible = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if eligible is None:
            continue
        rows[pivot], rows[eligible] = rows[eligible], rows[pivot]
        inv = mul(rows[pivot][col], rows[pivot][col])
        rows[pivot] = [mul(inv, x) for x in rows[pivot]]
        for i, row in enumerate(rows):
            if i != pivot:
                c = row[col]
                rows[i] = [x ^ mul(c, y) for x, y in zip(row, rows[pivot])]
        pivot += 1
    return tuple(tuple(row) for row in rows[:pivot])


def frobenius(space):
    return tuple(tuple(mul(x, x) for x in row) for row in space)


def image(matrix, row):
    values = []
    for output in matrix:
        total = 0
        for a, b in zip(output, row):
            total ^= mul(a, b)
        values.append(total)
    return tuple(values)


def joint(space, maps):
    return len(reduce_rows([image(m, w) for w in space for m in maps]))


def all_spaces():
    vectors = list(product(range(4), repeat=3))
    lines = {reduce_rows([v]) for v in vectors if any(v)}
    planes = {reduce_rows(u + v) for u in lines for v in lines if u != v}
    return {(), reduce_rows([(1, 0, 0), (0, 1, 0), (0, 0, 1)])} | lines | planes


def main():
    spaces = all_spaces()
    rational = {w for w in spaces if frobenius(w) == w}
    require((len(spaces), len(rational)) == (44, 16), "Grassmannian count")
    pencils = [
        (((1, 2, 3), (0, 0, 0)), ((0, 0, 0), (0, 0, 0))),
        (((1, 2, 0), (0, 1, 2)), ((0, 2, 1), (2, 1, 0))),
        (((1, 0, 0), (0, 1, 0)), ((1, 0, 0), (0, 1, 0))),
    ]
    unequal_single = False
    for maps in pencils:
        ranks = {w: joint(w, maps) for w in spaces}
        means = {w: Fraction(ranks[w] + ranks[frobenius(w)], 2) for w in spaces}
        points = set((len(w), rank) for w, rank in means.items())
        # Crossings and open intervals cover every possible set of minimizers.
        crossings = sorted({(r1 - r2) / (k1 - k2)
                            for (k1, r1), (k2, r2) in combinations(points, 2)
                            if k1 != k2})
        slopes = [crossings[0] - 1, crossings[-1] + 1] + crossings
        slopes.extend((a + b) / 2 for a, b in zip(crossings, crossings[1:]))
        for slope in slopes:
            cost = {w: means[w] - slope * len(w) for w in spaces}
            best = min(cost.values())
            require(best == min(cost[w] for w in rational), "descent of support value")
            minima = [w for w in spaces if cost[w] == best]
            for dim in (min(map(len, minima)), max(map(len, minima))):
                ends = [w for w in minima if len(w) == dim]
                require(len(ends) == 1 and ends[0] in rational, "extreme row space")
            unequal_single |= min(ranks[w] - slope * len(w) for w in spaces) < best
    require(unequal_single, "a single embedding must give a spurious lower value")
    line = ((1, 0, 0),)
    require(joint(line, pencils[-1]) == 1 and sum(joint(line, [m]) for m in pencils[-1]) == 2,
            "joint versus separate differential spans")
    print("PASS: 44 geometric spaces, 16 descended spaces, joint-rank and conjugation controls")


if __name__ == "__main__":
    main()
