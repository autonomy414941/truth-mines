"""Exact coefficient checks for the four-dimensional Gluck boundary criterion."""

from itertools import product
from math import gcd, isqrt, prod


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def multiply(left, right):
    """Multiply in Z[T,U]/(T^3,U^2), with coefficient indices (i,j)."""
    terms = {}
    for (i, j), c in left.items():
        for (k, m), d in right.items():
            degree = i + k, j + m
            if degree[0] <= 2 and degree[1] <= 1:
                terms[degree] = terms.get(degree, 0) + c * d
    return {key: value for key, value in terms.items() if value}


def chern_product(roots):
    result = {(0, 0): 1}
    for base_root, sphere_root in roots:
        result = multiply(result, {(0, 0): 1, (1, 0): base_root, (0, 1): sphere_root})
    return result


def verify_chern_classes():
    # Each coefficient on either side has degree at most two in each
    # base root. Agreement on this three-point tensor grid is an identity.
    mutations_detected = [False, False, False]
    for r, s, line, v in product(range(3), repeat=4):
        a, b, y = r + s, r * s, -v * v
        numerator = chern_product([(r, 0), (s, 0), (line, 1), (v, 1), (-v, 1)])
        denominator = chern_product([(0, 1), (0, 1), (line, 0), (v, 0), (-v, 0)])
        mixed = b - a * line + line * line - 2 * y
        expected = {(0, 0): 1, (1, 0): a, (2, 0): b,
                    (0, 1): 1, (1, 1): a - line, (2, 1): mixed}
        require(multiply(denominator, expected) == numerator, "virtual Chern classes")
        for i, (degree, wrong_value) in enumerate([
            ((0, 1), 0), ((1, 1), a + line), ((2, 1), mixed + 2 * y)
        ]):
            wrong = dict(expected)
            wrong[degree] = wrong_value
            if multiply(denominator, wrong) != numerator:
                mutations_detected[i] = True
    require(all(mutations_detected), "undetected Chern-class mutation")
    return 3**4


def verify_lift_change():
    def obstruction(a, b, x):
        return b - a * x + x * x

    for a, b, x, line in product(range(-1, 2), repeat=4):
        new_a, new_b = a + 2 * line, b + a * line + line * line
        require(obstruction(new_a, new_b, x + line) == obstruction(a, b, x),
                "scalar twist")
        axis_line = a - x
        require(b - a * axis_line + axis_line**2 == obstruction(a, b, x),
                "choice of line in the sufficiency construction")
    require(obstruction(2, 1, 0) != obstruction(0, 0, 0),
            "control omitting the change of x")
    return 3**4


def verify_torsion():
    # Model a cyclic top group and zero H^2. Compute the image and kernel
    # of doubling by direct enumeration, independently of the gcd formula.
    for order in range(1, 65):
        doubles = {2 * n % order for n in range(order)}
        obstructed = {b for b in range(order) if 2 * b % order == 0 and b not in doubles}
        predicted = {order // 2} if order % 4 == 2 else set()
        require(obstructed == predicted, "cyclic torsion test")
        require(len(doubles) == order // gcd(order, 2), "image of doubling")

    # A CP^2 summand supplies a generator with odd square. Compare with
    # the mapping torus, which has the same top group but zero H^2.
    b = 1
    require(all((b + x * x) % 2 for x in [0]), "mapping torus obstruction")
    require(any((b + x * x) % 2 == 0 for x in [0, 1]), "odd square correction")
    require(2 % 4 in {2 * j % 4 for j in range(4)}, "order two may be divisible")
    # The determinant-one splitting roots j,-j give c2=-j^2 <= 0
    # on CP^2, whereas b=+1 satisfies the family criterion.
    def splits_into_inverse_lines(second_chern):
        return second_chern <= 0 and isqrt(-second_chern)**2 == -second_chern

    require(not splits_into_inverse_lines(1) and (1 + 1**2) % 2 == 0,
            "odd square correction without a splitting")
    require(splits_into_inverse_lines(-9) and not splits_into_inverse_lines(-8),
            "integral inverse-line splitting controls")
    return 64


def verify_mapping_tori():
    # A signed diagonal orthogonal map on R^4 fixes a point of S^3
    # if it has a +1 eigenvalue. With that point as the zero-cell of
    # S^3 its chain map on the three-cell has degree det. The mapping
    # torus cochain complex then has groups Z in degrees 0,1,3,4,
    # and the sole potentially nonzero coboundary is 1-det in degree 3.
    for signs in product([-1, 1], repeat=4):
        if 1 not in signs:
            continue
        top_relation = 1 - prod(signs)
        if signs == (1, -1, -1, -1):
            require(top_relation == 2, "quaternion conjugation top relation")
        if signs == (1, 1, 1, 1):
            require(top_relation == 0, "product mapping torus has free top group")
        require((top_relation == 2) == (signs.count(-1) % 2 == 1),
                "mapping torus differential")
    return 15


if __name__ == "__main__":
    print(f"PASS: {verify_chern_classes()} unisolvent Chern specializations, "
          f"{verify_lift_change()} lift specializations, "
          f"{verify_torsion()} cyclic coefficient groups, {verify_mapping_tori()} mapping tori; negative controls detected.")
