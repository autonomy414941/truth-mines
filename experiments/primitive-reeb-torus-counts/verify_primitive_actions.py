"""Replay finite arithmetic models for primitive action counts and regular sheets."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def expect_rejection(function, message):
    try:
        function()
    except ValueError as exc:
        require(str(exc) == message, f"unexpected negative-control result: {exc}")
    else:
        raise ValueError(f"negative control escaped: {message}")


def action_numerator(k, rotation):
    """25 times the squared support height of an ellipsoid of semiaxes 1,2,3,..."""
    a, b = rotation
    x, y, *tail = k
    front = (a * x + b * y) ** 2 + 4 * (-b * x + a * y) ** 2
    return front + 25 * sum(i * i * z * z for i, z in enumerate(tail, 3))


def direct_count(n, cutoff, rotation, primitive=True, inclusive=False):
    threshold = 25 * cutoff ** 2
    count = 0
    for k in product(range(-cutoff, cutoff + 1), repeat=n):
        if not any(k) or (primitive and gcd(*k) != 1):
            continue
        value = action_numerator(k, rotation)
        if value < threshold or (inclusive and value == threshold):
            count += 1
    return count


def nonzero_dilated_count(n, cutoff, rotation, divisor):
    """Slice the dilated ellipsoid into integral intervals in its last axis."""
    bound = cutoff // divisor
    total = 0
    for prefix in product(range(-bound, bound + 1), repeat=n - 1):
        remaining = 25 * cutoff ** 2 - 1
        remaining -= divisor ** 2 * action_numerator((*prefix, 0), rotation)
        if remaining >= 0:
            last = isqrt(remaining) // (5 * divisor * n)
            total += 2 * last + 1
    return total - 1


def mobius_values(limit):
    values = [0] * (limit + 1)
    values[1] = 1
    for d in range(1, limit + 1):
        for multiple in range(2 * d, limit + 1, d):
            values[multiple] -= values[d]
    return values


def verify_ellipsoids():
    for n, cutoffs in ((3, (1, 3, 5, 9)), (4, (2, 4, 6))):
        for cutoff in cutoffs:
            mu = mobius_values(cutoff)
            for rotation in ((5, 0), (3, 4)):
                inverted = sum(
                    mu[d] * nonzero_dilated_count(n, cutoff, rotation, d)
                    for d in range(1, cutoff + 1)
                )
                direct = direct_count(n, cutoff, rotation)
                require(direct == inverted, "primitive lattice count differs")
    # At cutoff 2 a unit-axis iterate lies on the boundary, and the primitive
    # pair on the second axis lies there as well.
    strict = direct_count(3, 2, (5, 0))
    require(strict == 2, "signed unit windings")
    expect_rejection(
        lambda: require(direct_count(3, 2, (5, 0), inclusive=True) == strict,
                        "closed cutoff accepted"),
        "closed cutoff accepted",
    )
    expect_rejection(
        lambda: require(direct_count(3, 5, (5, 0), primitive=False)
                        == direct_count(3, 5, (5, 0)), "iterate accepted"),
        "iterate accepted",
    )


def polynomial_with_roots(roots):
    coefficients = [Fraction(1)]
    for root in roots:
        expanded = [Fraction(0)] * (len(coefficients) + 1)
        for degree, coefficient in enumerate(coefficients):
            expanded[degree] -= root * coefficient
            expanded[degree + 1] += coefficient
        coefficients = expanded
    return coefficients


def evaluate(coefficients, x):
    value = Fraction(0)
    for coefficient in reversed(coefficients):
        value = value * x + coefficient
    return value


def derivative(coefficients):
    return [i * a for i, a in enumerate(coefficients) if i]


def validate_window(heights, determinants, low, high):
    require(all(determinants), "singular normal sheet")
    require(all(low < h < high for h in heights), "action outside window")
    require(len(set(heights)) == len(heights), "coincident marked actions")


def determinant(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def check_chord_derivative(x, z, zx, zy, zxx, zyy, action):
    # At y=0 the normal velocity is W/H with H=z-x*zx and W=(-zx,-zy,1).
    h = z - x * zx
    normal = (-zx, -zy, 1)
    velocity = tuple(a / h for a in normal)
    half = action / 2
    require(tuple(half * a for a in velocity) == (1, -Fraction(3, 2), Fraction(7, 2)),
            "wrong half-period endpoint")
    hx = -x * zxx
    vx = tuple(half * (da * h - a * hx) / h ** 2
               for da, a in zip((-zxx, 0, 0), normal))
    vy = (0, -half * zyy / h, 0)
    jacobian = determinant(vx, vy, velocity)
    require(jacobian == half ** 2 * zxx * zyy / h ** 3, "endpoint Jacobian")
    require(jacobian != 0, "nontransverse chord")


def first_real_hit(k):
    # Normalize the proposed full period to one. One nonzero coordinate
    # lists all possible first hits; intersect with the remaining coordinates.
    step = 2 * max(abs(a) for a in k)
    for numerator in range(1, step + 1):
        t = Fraction(numerator, step)
        if all((2 * t * a).denominator == 1 for a in k):
            return t
    raise ValueError("missing full-period hit")


def verify_first_chords():
    for k in ((1, 0), (0, -1), (6, -5), (2, -3, 7), (0, -10, 21, 14)):
        require(first_real_hit(k) == Fraction(1, 2), "early Legendrian hit")
        require(any(a % 2 for a in k), "coincident chord endpoints")
        doubled = tuple(2 * a for a in k)
        require(first_real_hit(doubled) == Fraction(1, 4), "doubled first return")
        expect_rejection(lambda: require(first_real_hit(doubled) == Fraction(1, 2),
                                         "early Legendrian hit"), "early Legendrian hit")


def verify_graph_windows():
    # z=1-(2x-3y)/7+eps*(P(x)+y^2), with k=(2,-3,7).
    # The roots of P' are the entire k-normal fiber in this graph patch.
    for size in (3, 6, 9):
        roots = [Fraction(2 ** j, 2 ** (size + 2)) for j in range(size)]
        first = polynomial_with_roots(roots)
        primitive_poly = [Fraction(0)] + [a / (i + 1) for i, a in enumerate(first)]
        eps = Fraction(1, 10 ** (2 * size))
        widths = Fraction(1, 10 ** size)
        heights = []
        determinants = []
        for x in roots:
            dz_dx = -Fraction(2, 7) + eps * evaluate(first, x)
            dz_dy = Fraction(3, 7)
            require((-7 * dz_dx, -7 * dz_dy, 7) == (2, -3, 7), "wrong winding")
            second = evaluate(derivative(first), x)
            require(second == prod(x - r for r in roots if x != r), "simple root")
            z = 1 - Fraction(2, 7) * x + eps * evaluate(primitive_poly, x)
            heights.append(2 * x + 7 * z)
            determinants.append(2 * eps ** 2 * second)
            check_chord_derivative(x, z, dz_dx, dz_dy, eps * second, 2 * eps, heights[-1])
            expect_rejection(
                lambda: check_chord_derivative(x, z, dz_dx, dz_dy, 0, 2 * eps, heights[-1]),
                "nontransverse chord",
            )
        low, high = 7 - widths / 2, 7 + widths / 2
        validate_window(heights, determinants, low, high)
        require(min(determinants) < 0 < max(determinants), "opposite sheets")
        expect_rejection(
            lambda: validate_window(heights, [0, *determinants[1:]], low, high),
            "singular normal sheet",
        )
        expect_rejection(
            lambda: validate_window([heights[1], *heights[1:]], determinants, low, high),
            "coincident marked actions",
        )
        expect_rejection(
            lambda: validate_window([high, *heights[1:]], determinants, low, high),
            "action outside window",
        )


def verify_return_map():
    # Local mixed generating function on a section, G(x,p) = x.p + B(p)
    # + c(x).p + V(x), with B(p)=(p1^2-2p2^2)/2. Its map satisfies
    # Q=G_p, J=G_x. On Q=x the time primitive is tau=Q.p-G+constant.
    # Choose V=c1^2/2-c2^2/4-U, so the reduced return time is constant+U.
    stationary = 0
    ordinary = 0
    for x, y in product((Fraction(0), Fraction(1, 3), Fraction(1)), repeat=2):
        c1, c2 = x + y * y, x * y
        p1, p2 = -c1, c2 / 2
        q1, q2 = x + p1 + c1, y - 2 * p2 + c2
        require((q1, q2) == (x, y), "nonzero lifted angle displacement")

        potential = (x * (1 - x)) ** 2 + y ** 2
        du_dx, du_dy = 2 * x * (1 - x) * (1 - 2 * x), 2 * y
        v = c1 ** 2 / 2 - c2 ** 2 / 4 - potential
        v_x = c1 - c2 * y / 2 - du_dx
        v_y = 2 * y * c1 - c2 * x / 2 - du_dy
        j1 = p1 + p1 + y * p2 + v_x
        j2 = p2 + 2 * y * p1 + x * p2 + v_y
        g = x * p1 + y * p2 + (p1 ** 2 - 2 * p2 ** 2) / 2 + c1 * p1 + c2 * p2 + v
        tau = 10 + q1 * p1 + q2 * p2 - g
        require(tau == 10 + potential, "return primitive")
        require((p1 - j1, p2 - j2) == (du_dx, du_dy), "restricted return identity")
        if du_dx == 0 and du_dy == 0:
            require((p1, p2) == (j1, j2), "critical return fails to close")
            stationary += 1
        else:
            expect_rejection(lambda: require((p1, p2) == (j1, j2), "false fixed point"),
                             "false fixed point")
            ordinary += 1
    require(stationary == 2 and ordinary == 7, "return-map sample coverage")


if __name__ == "__main__":
    verify_ellipsoids()
    print("PASS signed primitive counts on axis-aligned and rotated ellipsoids in dimensions 3 and 4")
    verify_graph_windows()
    print("PASS exact regular graph sheets and distinct same-winding actions for 3, 6 and 9 sheets")
    verify_first_chords()
    print("PASS half-period chord endpoints, first hits and transverse endpoint derivatives")
    verify_return_map()
    print("PASS reduced time and fixed-point equation for an exact twist return map")
    print("PASS negative controls for iterates, strict cutoff, degeneracy, equal heights, window escape and early chord hits")
