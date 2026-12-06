"""Exact alcove certificate and controls for separated cusp flags."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Row j contains the logarithmic exponents of the unit theta - a_j.
UNITS = ((-2, 0, 1, 1), (0, -2, 1, 1),
         (1, 1, -3, 1), (1, 1, 1, -3))
TRANSLATIONS = ((0, 0, 0), (1, -1, 0), (2, -1, 0), (1, 0, 0),
                (0, -1, 0), (2, 0, 0), (-1, 0, 0))


def shifted(row, shift):
    return tuple(x + sum(n * unit[i] for n, unit in zip(shift, UNITS))
                 for i, x in enumerate(row))


def chart(values):
    # A column is certified when its leading embedding has not appeared yet.
    winners = []
    heights = []
    for _ in range(4):
        i = max(range(4), key=values.__getitem__)
        if i in winners or values.count(values[i]) != 1:
            return None
        winners.append(i)
        heights.append(values[i])
        values = tuple(x + y for x, y in zip(values, UNITS[i]))
    return winners, heights


def certify_cell(origin, ordering):
    vertices = [origin]
    for i in reversed(ordering):
        row = list(vertices[-1])
        row[i] += 1
        vertices.append(tuple(row))
    center = tuple(Fraction(sum(col), 4) for col in zip(*vertices))
    for shift in TRANSLATIONS:
        result = chart(shifted(center, shift))
        if result is None:
            continue
        winners, heights = result
        sorted_columns = sorted(range(4), key=heights.__getitem__)
        require(len(set(heights)) == 4, "ambiguous axial sorting")
        for vertex in vertices:
            values = shifted(vertex, shift)
            leading = []
            for winner in winners:
                require(values[winner] == max(values), "dominance fails on simplex")
                leading.append(values[winner])
                values = tuple(x + y for x, y in zip(values, UNITS[winner]))
            ordered = [leading[i] for i in sorted_columns]
            require(ordered == sorted(ordered), "axial order changes inside simplex")
        return tuple(winners[i] for i in sorted_columns)
    raise ValueError("no covering Newton chart")


def verify_cells():
    periods = tuple(tuple(row[i] - row[3] for i in range(3))
                    for row in UNITS[:3])
    require(periods == ((-3, -1, 0), (-1, -3, 0), (0, 0, -4)), "periods")
    sizes = Counter(certify_cell((r, 0, s, 0), p)
                    for r in range(8) for s in range(4)
                    for p in permutations(range(3)))
    require(len(sizes) == 24 and sum(sizes.values()) == 192, "incomplete partition")
    for flag, count in sizes.items():
        slots = frozenset((flag.index(0), flag.index(1)))
        if slots in ({0, 1}, {2, 3}):
            expected = 7
        elif slots in ({0, 2}, {1, 3}):
            expected = 8
        else:
            expected = 9
        require(count == expected, "wrong flag frequency")
    require(sizes[(0, 1, 2, 3)] != 192 // 24, "uniformity control")
    require(chart((0, 0, 0, 0)) is None, "wall control")
    # Balance checked independently of exterior matrix conventions.
    for sigma in permutations(range(4)):
        total = 0
        for pi, count in sizes.items():
            tau = tuple(sigma.index(i) for i in pi)
            j = tau[0]
            length = 1
            while j != 0:
                j = tau[j]
                length += 1
            if length == 4:
                total += count
        require(total == 48, "translated cycle event")
    return sizes


def root_controls():
    for m in (20, 50, 100):
        centers = (0, 1, m, 2 * m)

        def polynomial(x):
            value = 1
            for a in centers:
                value *= x - a
            return value - 1

        for j, a in enumerate(centers):
            others = [b for b in centers if b != a]
            derivative = 1
            for b in others:
                derivative *= a - b
            endpoint = a + Fraction(2, derivative)
            require(abs(a - endpoint) < Fraction(1, 4), "overlapping root boxes")
            require(polynomial(a) < 0 < polynomial(endpoint), "missing real root")
            require(sum(UNITS[j]) == 0, "unit norm")


def area(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def periodic_degree_controls():
    # A rational piecewise-affine height map on a triangulated 2-torus.
    nodes = (((0, 1), (4, 0), (1, 5)), ((-2, 3), (5, 6), (3, -2)),
             ((3, 4), (1, -1), (-2, 0)))
    triangles = []
    for i, j in product(range(3), repeat=2):
        a, b = nodes[i][j], nodes[(i + 1) % 3][j]
        c, d = nodes[(i + 1) % 3][(j + 1) % 3], nodes[i][(j + 1) % 3]
        triangles.extend(((a, b, c), (a, c, d)))
    tested = 0
    detected = 0
    reflected = [triangles[0][::-1], *triangles[1:]]
    def signs_at(z, faces):
        signed = []
        for a, b, c in faces:
            orientation = area(a, b, c)
            sides = (area(a, b, z), area(b, c, z), area(c, a, z))
            if orientation and all(k * orientation > 0 for k in sides):
                signed.append(1 if orientation > 0 else -1)
        return signed

    for i, j in product(range(-7, 15), repeat=2):
        z = (Fraction(i, 3) + Fraction(1, 101), Fraction(j, 3) + Fraction(1, 103))
        signed = signs_at(z, triangles)
        if signed:
            require(sum(signed) == 0, "localized signed degree")
            detected += sum(signs_at(z, reflected)) != 0
            tested += 1
    require(tested >= 100, "ineffective degree tests")
    require(detected > 0, "reflected triangle missed by all degree tests")
    return tested, detected


if __name__ == "__main__":
    counts = verify_cells()
    root_controls()
    samples, detected = periodic_degree_controls()
    print("192 certified open simplices, 24 flags:", sorted(Counter(counts.values()).items()))
    print("24 translated cycle laws, 12 rational root brackets,", samples,
          "nonempty localized degree tests;", detected, "detect the reversed triangle.")
