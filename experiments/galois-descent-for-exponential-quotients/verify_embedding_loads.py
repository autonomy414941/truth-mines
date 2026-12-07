"""Check the compressed rank polygon by direct images, and descent atoms by cosets."""

from fractions import Fraction
from itertools import permutations
from math import gcd


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def spaces(n):
    known = {frozenset([0])}
    layer = known.copy()
    for _ in range(n):
        layer = {u | frozenset(x ^ v for x in u)
                 for u in layer for v in range(1 << n) if v not in u}
        known.update(layer)
    return known


def compression():
    total = 0
    for n in range(2, 6):
        subspaces = spaces(n)
        for a in range(1, n):
            masks = [sum(1 << ((i + j) % n) for j in range(a)) for i in range(n)]
            for weights in ([1] * n, [1] + [0] * (n - 1), list(range(n)),
                            [int(i % gcd(n, a) == 0) for i in range(n)]):
                denom = sum(weights)
                loads = [sum(w for w, mask in zip(weights, masks) if mask & (1 << j))
                         for j in range(n)]
                projected = [None] * (n + 1)
                for space in subspaces:
                    k = len(space).bit_length() - 1
                    score = sum(w * (len({x & mask for x in space}).bit_length() - 1)
                                for mask, w in zip(masks, weights))
                    if projected[k] is None or score < projected[k]:
                        projected[k] = score
                predicted = [sum(sorted(loads)[:k]) for k in range(n + 1)]
                require(projected == predicted, "sorted-load profile")
                drop = max(Fraction(a * k, n) - Fraction(v, denom)
                           for k, v in enumerate(projected))
                expected = sum(abs(Fraction(h, denom) - Fraction(a, n)) for h in loads) / 2
                require(drop == expected, "total-variation formula")
                cyclic = all(weights[j] == weights[(j - a) % n] for j in range(n))
                require((drop == 0) == cyclic, "periodicity criterion")
                if weights.count(0) == n - 1:
                    require(drop == Fraction(a * (n - a), n) and drop > 0,
                            "one-conjugate relaxation")
                total += 1
    return total


def compose(g, h):
    return tuple(g[h[i]] for i in range(len(g)))


def cosets():
    group = list(permutations(range(4)))
    subgroup = [g for g in group if set(g[:2]) == {0, 1} and g[2:] == (2, 3)]
    larger = [g for g in group if g[3] == 3]
    translate = (0, 1, 3, 2)
    selected = {compose(translate, h) for h in larger}
    coset = lambda g, h: frozenset(compose(g, x) for x in h)
    right = [x for x in group if {compose(s, x) for s in selected} == selected]
    left = [x for x in group if coset(x, selected) == selected]
    orbit = {coset(g, selected) for g in group}
    atoms = {}
    for x in group:
        key = frozenset(s for s in orbit if x in s)
        atoms.setdefault(key, set()).add(x)
    actual = {frozenset(block) for block in atoms.values()}
    require(set(subgroup) < set(right), "intermediate subgroup in nonnormal example")
    require(actual == {coset(g, right) for g in group}, "restriction fibers")
    require(actual != {coset(g, left) for g in group}, "left stabilizer negative control")
    require(len({coset(g, subgroup) for g in group}) == 12 and len(actual) == 4,
            "twelve embeddings grouped into four fibers")


if __name__ == "__main__":
    cases = compression()
    cosets()
    print(f"PASS: {cases} full weighted profiles and a nonnormal 12-embedding coset test")
