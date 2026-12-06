"""Exact checks of spiral placement ranks and the explicit square certificate."""

from fractions import Fraction as F
from itertools import combinations, permutations, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def determinant(rows):
    """Leibniz formula for the small determinants in this certificate."""
    n = len(rows)
    result = 0
    for order in permutations(range(n)):
        inversions = sum(a > b for a, b in combinations(order, 2))
        term = (-1) ** inversions
        for i, j in enumerate(order):
            term *= rows[i][j]
        result += term
    return result


def inverse(matrix):
    denominator = determinant(matrix)
    require(denominator != 0, "singular certificate matrix")
    size = len(matrix)
    rows = []
    for i in range(size):
        row = []
        for j in range(size):
            minor = [r[:i] + r[i + 1:] for k, r in enumerate(matrix) if k != j]
            row.append(F((-1) ** (i + j) * determinant(minor), denominator))
        rows.append(row)
    return rows


def gram(x, y, vertical_weight):
    return x[0] * y[0] + vertical_weight * x[1] * y[1]


def placed_point(q, placement):
    cx, cy, dx, dy = placement
    return cx + dx * q[0] - dy * q[1], cy + dy * q[0] + dx * q[1]


def squared_radius(q, placement, weight):
    point = placed_point(q, placement)
    return gram(point, point, weight)


def radius_jacobian(qs, placement, weight):
    rows = []
    for q in qs:
        x, y = q
        point = placed_point(q, placement)
        tangents = [(1, 0), (0, 1), (x, y), (-y, x)]
        rows.append([2 * gram(point, tangent, weight) for tangent in tangents])
    return rows


def circular_phase_determinant(qs, placement, power):
    # Gauge: d is positive real, and the three variables are cx, cy, dx.
    rows = radius_jacobian(qs, placement, 1)
    for i, q in enumerate(qs):
        squared = squared_radius(q, placement, 1)
        require(squared != 0, "phase pole at a test vertex")
        derivative = power * F(squared) ** (power - 1)
        rows[i] = [derivative * value for value in rows[i][:3]]
    return determinant([[x - y for x, y in zip(row, rows[0])] for row in rows[1:]])


def verify_ranks():
    grid = list(product(range(3), repeat=2))
    templates = list(combinations(grid, 4))
    collinear = ((-2, 0), (0, 0), (1, 0), (4, 0))
    templates.append(collinear)
    circular = [(F(3, 2), F(y, 19), F(1, 31), 0) for y in (2, 4, 7, 11)]
    elliptic = [(F(3, 2), F(y, 19), F(1, 31), F(1, 43)) for y in (2, 4, 7, 11)]
    for qs in templates:
        require(any(circular_phase_determinant(qs, x, -1) for x in circular),
                "missing a circular inverse-square rank witness")
        elliptic_witness = any(determinant(radius_jacobian(qs, x, 4)) for x in elliptic)
        require(elliptic_witness == (qs != collinear), "unexpected elliptical radius rank")

    square = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for x in circular:
        require(circular_phase_determinant(square, x, 1) == 0,
                "quadratic circular phase must lose rank on a square")
        require(circular_phase_determinant(collinear, x, 1) == 0,
                "quadratic circular phase must lose rank on four collinear points")
    for x in elliptic:
        require(determinant(radius_jacobian(square, x, 1)) == 0,
                "circular level sets cannot have four independent squared radii")
    print(f"PASS: exact inverse-square and elliptical rank checks on {len(templates)} templates")


def verify_fermat_spectrum():
    # Parameterize the real hyperbola x^2-y^2=a^2-b^2 by x-y.
    # For q=(a,b), -q, (a,-b), -(a,-b), this fixes the real
    # parts of both opposite-pair products at zero before rotation.
    a, b = 4, 3
    delta = a * a - b * b
    scale = F(1, 26)
    x_minus_y = F(1, 8)
    x_plus_y = delta / x_minus_y
    x = (x_plus_y + x_minus_y) / 2
    y = (x_plus_y - x_minus_y) / 2
    require(x * x - y * y == delta, "failed to reach the rectangle hyperbola")
    q = ((a, b), (-a, -b), (a, -b), (-a, b))
    points = [(scale * (x + u), scale * (y + v)) for u, v in q]
    radii = [gram(p, p, 1) for p in points]
    require(all(1 < s < 4 for s in radii), "Fermat witness left the annulus")
    require(radii[0] + radii[1] == radii[2] + radii[3], "opposite sums changed")
    for p, r in ((points[0], points[1]), (points[2], points[3])):
        prod_real = p[0] * r[0] - p[1] * r[1]
        prod_imag = p[1] * r[0] + p[0] * r[1]
        require(prod_real == 0 and prod_imag > 0, "opposite argument sums disagree")
    dx = (1 - delta / x_minus_y ** 2) / 2
    dy = (-1 - delta / x_minus_y ** 2) / 2
    require(x * dy - y * dx == -delta / x_minus_y != 0,
            "nonsquare radius chart lost its two independent phases")

    # Along either asymptote the first angular term after eliminating scale
    # is a nonzero multiple of the area determinant of the two diagonals.
    u, v = q[0], q[2]
    for e in product((-1, 1), repeat=2):
        dot_u, dot_v = gram(e, u, 1), gram(e, v, 1)
        cross_u = e[0] * u[1] - e[1] * u[0]
        cross_v = e[0] * v[1] - e[1] * v[0]
        coefficient = dot_u * cross_v - dot_v * cross_u
        area = u[0] * v[1] - u[1] * v[0]
        require(dot_u != 0 and coefficient == gram(e, e, 1) * area != 0,
                "angular cancellation on a nonsquare Fermat branch")

    # In turns, subtract the common mean of the two opposite-pair phases.
    # Test congruence of all four residuals, including odd-even label pairs.
    for k, j in product(range(-6, 7), repeat=2):
        phases = (F(k, 2), F(-k, 2), F(j, 2), F(-j, 2))
        common_rotation = all((value - phases[0]).denominator == 1 for value in phases)
        require(common_rotation == ((k - j) % 2 == 0), "wrong Fermat label sublattice")

    # For a square write c/d=x+iy. Reality of (z^2-1)/(z^2+1)
    # amounts to 4xy=0; either axis makes opposite radii equal.
    for x, y in product(range(-3, 4), repeat=2):
        real, imag = x * x - y * y, 2 * x * y
        product_imag = imag * (real + 1) - (real - 1) * imag
        require(product_imag == 4 * x * y, "square product identity failed")
        sq = ((1, 0), (-1, 0), (0, 1), (0, -1))
        s = [squared_radius(pt, (x, y, 1, 0), 1) for pt in sq]
        require((s[0] == s[1] or s[2] == s[3]) == (product_imag == 0),
                "equal-radius obstruction on square axes failed")
    print("PASS: Fermat-arm two-phase rectangle witness and square obstruction")


def box_certificate():
    square = ((1, 0), (0, 1), (-1, 0), (0, -1))
    center = (0, 0, F(1, 2), F(1, 2))
    width = F(1, 40)
    directions = list(product((-width, width), repeat=4))
    jacobian = radius_jacobian(square, center, 4)
    expected = [[1, 4, 1, 4], [-1, 4, 4, 1], [-1, -4, 1, 4], [1, -4, 4, 1]]
    require(jacobian == expected, "incorrect first-order coefficients")
    inv = inverse(jacobian)
    for i, row in enumerate(inv):
        for j in range(4):
            require(sum(row[k] * jacobian[k][j] for k in range(4)) == int(i == j),
                    "cofactor inverse failed multiplication check")
    norm = max(sum(map(abs, row)) for row in inv)
    require(norm == 1, "incorrect inverse infinity norm")

    remainder_max = 0
    for q, row in zip(square, jacobian):
        base = squared_radius(q, center, 4)
        require(base == F(5, 4), "incorrect central squared radius")
        base_point = placed_point(q, center)
        for v in directions:
            placement = [x + y for x, y in zip(center, v)]
            point = placed_point(q, placement)
            require(all(x * y > 0 for x, y in zip(base_point, point)),
                    "argument branch crosses a quadrant boundary")
            linear = sum(x * y for x, y in zip(row, v))
            remainder = squared_radius(q, placement, 4) - base - linear
            require(remainder == squared_radius(q, v, 4), "inexact quadratic expansion")
            remainder_max = max(remainder_max, remainder)
    # The quadratic remainder is convex, and vertex coordinates are affine.
    # Thus the maxima and the sign bounds on vertices extend over the full cube.
    require(remainder_max == F(1, 80), "incorrect extremal quadratic remainder")

    def radius_budget(turn_scale, label_width):
        return norm * (remainder_max + label_width + F(1, turn_scale))

    require(radius_budget(400, F(1, 100)) <= width, "cube inclusion fails at N=400")
    require(radius_budget(399, F(1, 100)) > width, "budget control below cutoff failed")
    require(radius_budget(400, F(1, 99)) > width, "oversized label box escaped control")

    turn_scale = 10_000
    side_count = sum(abs(F(k, turn_scale) - F(5, 4)) <= F(1, 100)
                     for k in range(turn_scale, 2 * turn_scale + 1))
    require(side_count == 201 and side_count ** 4 == 1_632_240_801,
            "inclusive four-dimensional lattice count changed")
    print(f"PASS: square chart, perturbation budget, and {side_count ** 4:,} square labels")


if __name__ == "__main__":
    verify_ranks()
    verify_fermat_spectrum()
    box_certificate()
