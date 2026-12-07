"""Check the four-colour Ramsey certificate using integer counts only."""

from collections import defaultdict
from copy import deepcopy
from functools import cache
from itertools import combinations, permutations, product
import json
from math import comb, prod
from pathlib import Path


TARGET = (3, 3, 4, 4)
ORDER = 429
COLOURS = range(4)
EDGES = tuple(combinations(range(4), 2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value):
    return type(value) is int


@cache
def ramsey_bound(sizes):
    """Neighbourhood recurrence, with just one non-elementary input."""
    if min(sizes, default=2) <= 1:
        return 1
    sizes = tuple(sorted(k for k in sizes if k > 2))
    if len(sizes) <= 1:
        return max(sizes, default=2)
    if sizes == (3, 3, 4):
        return 30  # Codish, Frank, Itzhakov and Miller
    bounds = [ramsey_bound(sizes[:i] + (k - 1,) + sizes[i + 1:])
              for i, k in enumerate(sizes)]
    naive = 2 - len(sizes) + sum(bounds)
    if sizes == (3, 4):
        # At naive - 1 = 9, any vertex would have odd degree 3 in colour 0.
        return naive - 1
    return naive


def edge(pattern, i, j):
    return pattern[EDGES.index(tuple(sorted((i, j))))]


def avoids(pattern):
    for colour, size in enumerate(TARGET):
        for clique in combinations(range(4), size):
            if all(edge(pattern, i, j) == colour for i, j in combinations(clique, 2)):
                return False
    return True


def cap_outside(root, rule):
    triangle = dict(zip(combinations(range(3), 2), root))
    def incident(i, j):
        return triangle[tuple(sorted((i, j)))]

    reduced = list(TARGET)
    for colour in COLOURS:
        prescribed = [i for i, c in enumerate(rule) if c == colour]
        largest = max(len(clique) for size in range(len(prescribed) + 1)
                      for clique in combinations(prescribed, size)
                      if all(incident(i, j) == colour for i, j in combinations(clique, 2)))
        reduced[colour] -= largest
    used = sum(all(c == -1 or (v != i and incident(v, i) == c)
                   for i, c in enumerate(rule)) for v in range(3))
    return ramsey_bound(tuple(reduced)) - 1 - used


def star_type(counts):
    return tuple(sorted(counts[:2]) + sorted(counts[2:]))


def degree_profiles(order):
    caps = [ramsey_bound(tuple(k - (i == j) for i, k in enumerate(TARGET))) - 1
            for j in COLOURS]
    deficit = sum(caps) - (order - 1)
    for a in range(min(deficit, caps[0]) + 1):
        for b in range(min(deficit - a, caps[1]) + 1):
            for c in range(min(deficit - a - b, caps[2]) + 1):
                d = deficit - a - b - c
                if 0 <= d <= caps[3]:
                    yield tuple(x - y for x, y in zip(caps, (a, b, c, d)))


@cache
def orbit_partition():
    remaining = {p for p in product(COLOURS, repeat=len(EDGES)) if avoids(p)}
    orbits = []
    colour_maps = [p for p in permutations(COLOURS) if tuple(TARGET[i] for i in p) == TARGET]
    vertex_maps = [tuple(EDGES.index(tuple(sorted((p[i], p[j])))) for i, j in EDGES)
                   for p in permutations(range(4))]
    while remaining:
        p = min(remaining)
        orbit = {tuple(c[p[i]] for i in v) for c in colour_maps for v in vertex_maps}
        require(orbit <= remaining, "inconsistent orbit partition")
        orbits.append(orbit)
        remaining.difference_update(orbit)
    return orbits


def evaluate(data, order=ORDER):
    rules = defaultdict(list)
    for weight, root, rule in data["caps"]:
        require(integer(weight) and weight >= 0, "negative or nonintegral cap multiplier")
        require(len(root) == 3 and all(integer(c) and c in COLOURS for c in root),
                "invalid root triangle")
        require(len(rule) == 3 and any(c != -1 for c in rule)
                and all(integer(c) and -1 <= c <= 3 for c in rule), "invalid cap rule")
        rules[tuple(root)].append((weight, rule, cap_outside(root, rule)))

    squares = defaultdict(list)
    for weight, colour, vector in data["squares"]:
        require(integer(weight) and weight >= 0, "invalid square multiplier")
        require(integer(colour) and colour in COLOURS and len(vector) == 16
                and all(integer(x) for x in vector), "invalid edge flag")
        squares[colour].append((weight, vector))

    stars = {}
    for weight, counts in data["stars"]:
        key = tuple(counts)
        require(integer(weight) and len(key) == 4 and all(integer(c) and c >= 0 for c in key)
                and sum(key) == 3 and star_type(key) == key and key not in stars,
                "invalid star weight")
        stars[key] = weight
    multisets = [(e, stars.get(star_type(e), 0)) for e in product(range(4), repeat=4)
                 if sum(e) == 3]
    profiles = 0
    margins = []
    for d in degree_profiles(order):
        mass = [(prod(comb(x, y) for x, y in zip(d, e)), w) for e, w in multisets]
        require(sum(h for h, _ in mass) == comb(order - 1, 3), "missing neighbour triples")
        margin = -sum(h * w for h, w in mass)
        require(margin >= 0, "positive expected star weight at a degree profile")
        margins.append(margin)
        profiles += 1

    scores = []
    orbits = orbit_partition()
    for orbit in orbits:
        total = 0
        for a, b, c, d, e, f in orbit:  # 01, 02, 03, 12, 13, 23
            star = (a, b, c)
            total += stars.get(star_type(tuple(star.count(i) for i in COLOURS)), 0)
            for w, rule, outside in rules.get((a, b, d), ()):
                hit = all(k == -1 or k == col for k, col in zip(rule, (c, e, f)))
                total += w * ((order - 3) * hit - outside)
            for w, h in squares.get(a, ()):
                first, second = h[4 * b + d], h[4 * c + e]
                total -= w * first * (first + (order - 3) * second)
        require(total > 0, "nonpositive labelled orbit sum")
        scores.append(total)
    return (profiles, min(margins), sum(map(len, orbits)), len(orbits), min(scores))


def reject(data, reason, order=ORDER):
    try:
        evaluate(data, order)
    except ValueError as exc:
        if reason in str(exc):
            return
        raise
    raise ValueError("negative control unexpectedly accepted")


def main():
    data = json.loads(Path(__file__).with_name("weights.json").read_text())
    result = evaluate(data)
    print("degree profiles {}, minimum degree margin {}; "
          "valid labelled patterns {}, orbits {}, minimum orbit sum {}".format(*result))
    # Evaluate the same coefficients at the next order down.
    reject(data, "nonpositive labelled orbit", order=ORDER - 1)
    altered = deepcopy(data)
    altered["caps"][0][0] = -1
    reject(altered, "negative or nonintegral")
    reject({**data, "squares": []}, "nonpositive labelled orbit")
    reject({**data, "stars": []}, "nonpositive labelled orbit")
    reject({**data, "stars": [[1, [0, 0, 0, 3]]]}, "positive expected")
    mixed = 198 + 3 * ORDER - 2  # Dauth's separate three-colour input
    print(f"Four-colour recurrence gives {mixed} and {4 * mixed - 2}")
    print("PASS including negative controls")


if __name__ == "__main__":
    main()
