"""Enumerate all vertex scores using positive roots in simple-root coordinates."""

from collections import deque
from functools import lru_cache
from itertools import product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def shifted(point, direction, multiple):
    return tuple(a - multiple * b for a, b in zip(point, direction))


def closure(seeds, neighbors):
    seen = set(seeds)
    queue = deque(seen)
    while queue:
        for point in neighbors(queue.popleft()):
            if point not in seen:
                seen.add(point)
                queue.append(point)
    return seen


def cartan_data(kind):
    if kind == "G2":
        return ((2, -3), (-1, 2)), (1, 3)
    if kind == "F4":
        return ((2, -1, 0, 0), (-1, 2, -1, 0),
                (0, -2, 2, -1), (0, 0, -1, 2)), (2, 2, 1, 1)
    n = int(kind[1:])
    if kind[0] == "A":
        edges = {(i, i + 1) for i in range(n - 1)}
    else:
        require(kind in ("E6", "E7", "E8"), "unknown diagram")
        edges = {(0, 2), (1, 3)} | {(i, i + 1) for i in range(2, n - 1)}
    return tuple(tuple(2 if i == j else -int((min(i, j), max(i, j)) in edges)
                       for j in range(n)) for i in range(n)), (1,) * n


@lru_cache(None)
def root_data(kind):
    cartan, lengths = cartan_data(kind)
    rank = len(cartan)
    basis = tuple(tuple(int(i == j) for j in range(rank)) for i in range(rank))
    roots = closure(basis, lambda r: (shifted(r, u, dot(row, r))
                                     for u, row in zip(basis, cartan)))
    positives = sorted(r for r in roots if min(r) >= 0)
    require(len(roots) == 2 * len(positives), "mixed-sign root")
    marks = max(positives, key=sum)
    require(all(all(x <= m for x, m in zip(r, marks)) for r in positives),
            "highest root comparison")
    reflections = []
    for root in positives:
        column = tuple(dot(row, root) for row in cartan)
        scaled = tuple(a * length for a, length in zip(root, lengths))
        twice_length = dot(scaled, column)
        require(twice_length > 0 and twice_length % 2 == 0, "root length")
        coroot = tuple(2 * a // twice_length for a in scaled)
        require(all(u * twice_length == 2 * a for u, a in zip(coroot, scaled)),
                "fractional coroot")
        reflections.append((root, coroot, column))
    return basis, marks, reflections


def vertex_profiles(kind, omitted):
    basis, marks, roots = root_data(kind)
    weight = basis[omitted - 1]
    cartan, _ = cartan_data(kind)
    columns = tuple(zip(*cartan))
    weights = closure([weight], lambda x: (shifted(x, col, a) for col, a in zip(columns, x)))
    profiles = []
    for vertex in range(len(marks) + 1):
        local = [(h, v) for r, h, v in roots
                 if vertex == 0 or r[vertex - 1] % marks[vertex - 1] == 0]
        remaining = weights.copy()
        components = []
        while remaining:
            x = min(remaining)
            orbit = closure([x], lambda y: (shifted(y, v, dot(y, h)) for h, v in local))
            require(orbit <= remaining, "inconsistent reflection orbit")
            remaining -= orbit
            dimension = sum(dot(x, h) != 0 for h, _ in local)
            components.append((len(orbit), dimension))
        profiles.append(sorted(components))
    return profiles


def scores(profiles):
    return tuple(sum(d + 1 for _, d in components) for components in profiles)


def twice_dimension(k, n):
    return k * (4 * n - 3 * k + 1)


def twice_excess(a, b, k):
    terms = (2 + twice_dimension(i, a) + twice_dimension(k - i, b)
             for i in range(max(0, k - b), min(k, a) + 1))
    return sum(terms) - 2 - twice_dimension(k, a + b)


def check_type_c():
    # On each range both expressions are polynomials of degree at most three
    # in each variable. Four distinct inputs per variable determine them.
    for x, y, z in product(range(4), repeat=3):
        k = x + 1
        a, b = k + y, k + y + z
        require(twice_excess(a, b, k) == k * (k - 1) * (2 * (a + b - k) - 1),
                "first range identity")

        a = x + 1
        k, b = a + y, a + y + z
        twice = a * ((a - 1) * (2 * a - 1) + (3 * a - 2) * y + y * y
                     + z * (2 * a - 2 + 4 * y))
        require(twice_excess(a, b, k) == twice, "middle range identity")

        h = x + 1
        a, b, k = h + y, h + z, h + y + z
        twice = ((y - z) ** 2 + x * (y * y + z * z) + (y + z) * (3 * x * x + 4 * x + 1)
                 + x * (x + 1) * (2 * x + 1))
        require(twice_excess(a, b, k) == twice, "last range identity")

    for k, gap in product(range(1, 5), repeat=2):
        n = k + gap
        edge = sum(1 + i * (n - i) + (k - i) * (n - k) for i in range(k + 1))
        require(6 * (edge - 1) - 3 * twice_dimension(k, n) == k * (k - 1) * (6 * n - 5 * k - 2),
                "central edge excess")
    require(twice_excess(2, 3, 1) == 0, "projective-space equality")
    require(twice_excess(2, 3, 2) > 0, "interior strictness")
    require(twice_excess(2, 3, 5) < 0, "Lagrangian endpoint reverses inequality")
    print("Type C: 192 exact polynomial interpolation values, 16 central-edge checks, 3 boundary controls")


def main():
    snapshot = {
        ("G2", 1): ((6, 6, 5), 5), ("G2", 2): ((6, 4, 5), 3),
        ("F4", 1): ((16, 16, 14, 12, 12), 8), ("F4", 4): ((16, 15, 14, 17, 19), 11),
        ("E6", 1): ((17, 17, 16, 16, 15, 16, 17), 12),
        ("E6", 2): ((22, 22, 23, 23, 26, 23, 22), 11),
        ("E7", 1): ((34, 37, 31, 36, 39, 36, 37, 34), 17),
        ("E7", 7): ((28, 28, 26, 26, 26, 26, 28, 28), 18),
        ("E8", 8): ((58, 55, 54, 61, 67, 60, 61, 64, 65), 29),
    }
    for (kind, i), (expected, index) in snapshot.items():
        components = vertex_profiles(kind, i)
        values = scores(components)
        require(values == expected, "exceptional score table")
        roots = root_data(kind)[2]
        require(sum(column[i - 1] for root, _, column in roots if root[i - 1]) == index,
                "Schubert sphere Chern number")
        print(kind, i, values, "optimum components", components[values.index(min(values))])
    for n in range(1, 8):
        for i in range(1, n + 1):
            require(scores(vertex_profiles(f"A{n}", i)) == (i * (n + 1 - i) + 1,) * (n + 1),
                    "type A Grassmannian")
    choices = vertex_profiles("G2", 2)
    require([[d for _, d in components] for components in choices] == [[5], [3], [1, 2]],
            "product component dimensions")
    for k in range(1, 6):
        totals = []
        for factors in product(choices, repeat=k):
            count = prod(map(len, factors))
            formula = count + sum(sum(d for _, d in f) * (count // len(f)) for f in factors)
            totals.append(sum(1 + sum(d for _, d in cells) for cells in product(*factors)))
            require(formula == totals[-1], "product sum versus component enumeration")
        require(min(totals) == 3 * k + 1, "product sharp minimum")
    require(choices[1] != choices[2] and scores(choices)[1] < scores(choices)[2],
            "involutions alone miss the G2 minimum")
    check_type_c()


if __name__ == "__main__":
    main()
