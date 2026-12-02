"""Interpret exact finite configurations and their inequalities."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def squared_distance(first, second):
    return sum((x - y) ** 2 for x, y in zip(first, second, strict=True))


def read_cut(cut, validate=True):
    terms = defaultdict(Fraction)
    kind = cut["kind"]
    if kind == "shell":
        # Section 4.2 of Bachoc, Passuello and Thiery, arXiv:1401.6140.
        if (cut["vertices"], cut["alpha"], Fraction(cut["squared_radius"])) != (120, 26, Fraction(1, 3)):
            raise ValueError("Unknown shell independence bound")
        terms[0] = 26
        terms[Fraction(1, 3)] = -120
        return tuple(terms.items()), Fraction(0)

    points = [tuple(Fraction(x) for x in p) for p in cut["points"]]
    if any(len(point) != 4 for point in points):
        raise ValueError("Expected four coordinates")
    if kind == "boolean":
        pairs = list(combinations_with_replacement(range(len(points)), 2))
        values = list(zip(pairs, map(Fraction, cut["coefficients"]), strict=True))
        rhs = Fraction(cut.get("rhs", 0))
        if validate and (rhs > 0 or any(sum(c for (i, j), c in values if bits[i] and bits[j]) < rhs
                                        for bits in product((0, 1), repeat=len(points)))):
            raise ValueError("Invalid Boolean inequality")
        for (i, j), coefficient in values:
            if coefficient:
                terms[squared_distance(points[i], points[j])] += coefficient
        return tuple(terms.items()), rhs
    if kind == "rooted":
        points, root = points[:-1], points[-1]
        divisor, alpha = cut["divisor"], cut["alpha"]
        if validate and (divisor <= 0 or len(set(points)) != len(points)
                         or alpha < independence(points, divisor)):
            raise ValueError("Invalid rooted inequality")
        terms[0] = alpha
        for point in points:
            terms[squared_distance(point, root) / divisor] -= 1
        return tuple(terms.items()), Fraction(0)
    raise ValueError(f"Unknown inequality type {kind}")


def independence(points, divisor):
    from functools import lru_cache

    adjacency = [0] * len(points)
    for i, j in combinations(range(len(points)), 2):
        if squared_distance(points[i], points[j]) == divisor:
            adjacency[i] |= 1 << j
            adjacency[j] |= 1 << i

    @lru_cache(maxsize=None)
    def number(mask):
        if not mask:
            return 0
        remaining = mask
        vertices = []
        while remaining:
            bit = remaining & -remaining
            vertices.append(bit.bit_length() - 1)
            remaining ^= bit
        vertex = max(vertices, key=lambda i: (adjacency[i] & mask).bit_count())
        rest = mask ^ (1 << vertex)
        neighbours = adjacency[vertex] & rest
        if not neighbours:
            return mask.bit_count()
        return max(number(rest), 1 + number(rest ^ neighbours))

    return number((1 << len(points)) - 1)
