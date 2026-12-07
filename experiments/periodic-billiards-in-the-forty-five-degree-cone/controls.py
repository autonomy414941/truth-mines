"""Check the unfolding against literal mirror reflections in Q(zeta_24)."""

from fractions import Fraction
from math import factorial
from compact import UNIT, empty_physical, forward, low_obtuse_angle, sincos
from cusp import make_box, covered
from unfolding import literal_sides, templates, word


def require(value, name):
    if not value:
        raise ArithmeticError(name)


def add(x, y, sign=1):
    return tuple(a + sign * b for a, b in zip(x, y))


def multiply(x, y):
    raw = [0] * 15
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            raw[i + j] += a * b
    for i in range(14, 7, -1):
        raw[i - 4] += raw[i]
        raw[i - 8] -= raw[i]
    return tuple(raw[:8])


ONE = (1,) + (0,) * 7
ZERO = (0,) * 8
ROOTS = [ONE]
for _ in range(23):
    ROOTS.append(multiply(ROOTS[-1], (0, 1, 0, 0, 0, 0, 0, 0)))


def conjugate(x):
    return tuple(sum(a * ROOTS[-i][j] for i, a in enumerate(x)) for j in range(8))


def twice_sine(k):
    return multiply(ROOTS[-6], add(ROOTS[k % 24], ROOTS[-k % 24], -1))


def direct(template):
    # alpha=pi/12, beta=pi/4. In these unrotated coordinates AB is positive real.
    vertices = [ZERO, twice_sine(4), multiply(ROOTS[1], twice_sine(3))]
    initial = vertices.copy()
    upper, lower = [], []
    for j, side in enumerate(literal_sides(template, 12)):
        start, end = vertices[(side + 1) % 3], vertices[(side + 2) % 3]
        upper.append(end if j % 2 == 0 else start)
        lower.append(start if j % 2 == 0 else end)
        edge = add(end, start, -1)
        (factor,) = [z for z in ROOTS if multiply(z, conjugate(edge)) == edge]
        offset = conjugate(add(vertices[side], start, -1))
        vertices[side] = add(start, multiply(factor, offset))
    shift = vertices[0]
    require(
        all(add(v, x, -1) == shift for v, x in zip(vertices, initial)),
        "literal closure",
    )

    def determinant(point):
        value = multiply(conjugate(shift), point)
        return add(value, conjugate(value), -1)

    return [{determinant(p) for p in points} for points in (upper, lower)]


def evaluate(height):
    result = ZERO
    for (k, m, n, q), coeff in height:
        angle = 3 * k + m
        sine = add(ROOTS[angle % 24], ROOTS[-angle % 24], -1)
        result = add(result, tuple(coeff * t for t in sine))
    return result


def controls(words):
    def atan_bounds(x):
        terms = [(-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(7)]
        return sorted((sum(terms[:-1]), sum(terms)))

    l5, h5 = atan_bounds(Fraction(1, 5))
    l239, h239 = atan_bounds(Fraction(1, 239))
    require(
        Fraction(333, 106)
        < 16 * l5 - 4 * h239
        <= 16 * h5 - 4 * l239
        < Fraction(355, 113),
        "Machin pi bracket",
    )
    for name, template in templates().items():
        expected = direct(template)
        for points, actual in zip(words[name], expected):
            require(
                {evaluate(p) for p in points} <= actual, "literal reflection mismatch"
            )
    try:
        word([[1, 0, 1]])
    except ValueError:
        pass
    else:
        raise ArithmeticError("accepted unbalanced word")
    unit_box = make_box((0, 1), (-1, 1), Fraction(1))
    require(
        covered(unit_box, [("left", [(0, 0, -1, 0)]), ("right", [(0, 0, 1, 0)])]),
        "seam coverage",
    )
    require(
        not covered(unit_box, [("left", [(-1, 0, -3, 0)]), ("right", [(-1, 0, 3, 0)])]),
        "uncovered open slab",
    )
    physical = ((UNIT // 2, 5 * UNIT // 8), (0, 2 * UNIT), (-UNIT // 64, UNIT // 64))
    require(
        not empty_physical(physical) and not low_obtuse_angle(physical),
        "invalid bypass",
    )
    quarter_turn = (2, 0, 0, 0)
    upper, lower = [((quarter_turn, 1),)], [()]
    require(forward(physical, (upper, lower, {quarter_turn})), "positive height gap")
    require(not forward(physical, (lower, upper, {quarter_turn})), "reversed height gap")
    require(not forward(physical, (lower, lower, set())), "zero height gap")
    # Tight alternating-series bounds independent of the verifier's recurrence.
    for v in (-5, -1, 0, 1, 5):
        x = Fraction(v, 2)
        for parity, interval in enumerate(reversed(sincos(int(x * UNIT)))):
            terms = [
                (-1) ** j * x ** (2 * j + parity) / factorial(2 * j + parity)
                for j in range(30)
            ]
            a, b = sorted((sum(terms), sum(terms[:-1])))
            require(
                interval[0] <= UNIT * a <= UNIT * b <= interval[1],
                "trigonometric enclosure",
            )
