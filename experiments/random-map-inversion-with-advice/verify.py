"""Finite checks for advice-only inversion, using labeled random tables."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import perm, prod


checks = Counter()


def check(group, result):
    if not result:
        raise ValueError(group)
    checks[group] += 1


def subsets(n):
    return [s for k in range(n + 1) for s in combinations(range(n), k)]


def check_hits(n):
    tables = list(product(range(n), repeat=n))
    profiles = defaultdict(list)
    for f in tables:
        profiles[tuple(f.count(i) for i in range(n))].append(f)
    guesses = tables if n < 4 else [tuple(range(n)), (1, 2, 3, 0), (0, 0, 1, 1), (1,) * n]
    for d in guesses:
        for s in subsets(n):
            t = len(s)
            compatible = len({d[y] for y in s}) == t
            tilted_sum = 0
            for loads, maps in profiles.items():
                hits = sum(all(f[d[y]] == y for y in s) for f in maps)
                check("profile intersections", hits * perm(n, t) ==
                      compatible * len(maps) * prod(loads[y] for y in s))
                tilted_sum += hits * 2 ** sum(loads[y] for y in s)
            # E[2^load(S) * hit(S)] at a possibly colliding guess.
            check("tilted intersections", tilted_sum ==
                  compatible * 2 ** t * (n + t) ** (n - t))
        weighted = sum(sum(loads[y] for y in range(n) if f[d[y]] == y)
                       for loads, maps in profiles.items() for f in maps)
        check("single message mean", n * weighted == (2*n - 1) * len(tables))


def check_layers_and_interpolation():
    n = 4
    for k in range(1, 4):
        # A table of polynomial evaluations over F_5, with output 4 sent to 0.
        book = set()
        for poly in product(range(5), repeat=k):
            values = tuple(sum(a * y**i for i, a in enumerate(poly)) % 5 for y in range(n))
            book.add(tuple(v if v < n else 0 for v in values))
        for f in product(range(n), repeat=n):
            loads = [f.count(y) for y in range(n)]
            top = sum(sorted(loads, reverse=True)[:k])
            check("dual load formula", top == min(k*h + sum(max(0, w-h) for w in loads)
                                                  for h in range(n + 1)))
            check("layer formula", top == sum(min(k, sum(w >= j for w in loads))
                                              for j in range(1, n + 1)))
            best = max(sum(loads[y] for y in range(n) if f[d[y]] == y) for d in book)
            check("interpolated coverage", best >= top)


def check_latin_exposure():
    n = 4
    for book in ([tuple((y+s) % n for y in range(n)) for s in range(n)],
                 [tuple(y ^ s for y in range(n)) for s in range(n)]):
        for old in product(range(n), repeat=2):
            for j in (1, 2):
                labels = [y for y in range(n) if old.count(y) == j]
                eligible = [sum(d[y] >= 2 for y in labels) for d in book]
                check("Latin incidence", sum(eligible) == 2 * len(labels))
                counts = []
                for fresh in product(range(n), repeat=2):
                    counts.append([sum(d[y] >= 2 and fresh[d[y]-2] == y for y in labels)
                                   for d in book])
                for s, r in combinations(range(n), 2):
                    for a, b in product((1, 2), repeat=2):
                        left = sum(x[s] >= a for x in counts)
                        right = sum(x[r] >= b for x in counts)
                        both = sum(x[s] >= a and x[r] >= b for x in counts)
                        check("conditional pair tails", len(counts) * both <= left * right)


def check_small_optima():
    # Search whole books as well as individual decoders.
    expected = {2: [Fraction(3, 4), Fraction(1)],
                3: [Fraction(5, 9), Fraction(22, 27), Fraction(25, 27)]}
    for n, targets in expected.items():
        maps = list(product(range(n), repeat=n))
        scores = [[sum(f.count(y) for y in range(n) if f[d[y]] == y) for f in maps]
                  for d in maps]
        for m, target in enumerate(targets, start=1):
            best = max(sum(map(max, zip(*book))) for book in combinations(scores, m))
            check("optimal finite success", Fraction(best, n * len(maps)) == target)


def check_controls():
    # Duplicating a Latin message can create strictly positive covariance.
    outcomes = [sum(f[y] == y for y in range(2)) >= 1
                for f in product(range(2), repeat=2)]
    check("duplicate-message control", len(outcomes)*sum(outcomes) > sum(outcomes)**2)
    # Conditioning on unit loads fixes the map to be a permutation.
    maps = [(0, 1), (1, 0)]
    joint = Fraction(sum(f == (0, 1) for f in maps), 2)
    check("independent-hits control", joint == Fraction(1, 2) and joint != Fraction(1, 4))
    # In a constant table a single correct occupied label serves both inputs.
    table = (0, 0)
    correct = [y for y in range(2) if table[y] == y]
    check("label-weight control", (sum(table.count(y) for y in correct), len(correct)) == (2, 1))
    # A repeated input cannot simultaneously equal two distinct output labels.
    repeated = (0, 0)
    actual = Fraction(sum(all(f[repeated[y]] == y for y in range(2)) for f in maps), len(maps))
    ignoring_collisions = Fraction(1 * 1, perm(2, 2))
    check("collision control", actual == 0 < ignoring_collisions)


if __name__ == "__main__":
    for size in (2, 3, 4):
        check_hits(size)
    check_layers_and_interpolation()
    check_latin_exposure()
    check_small_optima()
    check_controls()
    for label, count in checks.items():
        print(f"{label}: {count} passed")
