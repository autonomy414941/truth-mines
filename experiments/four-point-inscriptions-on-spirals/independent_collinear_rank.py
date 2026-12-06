"""Recompute the collinear rank obstruction using generalized binomial coefficients."""

from fractions import Fraction
from math import comb, factorial, prod


def coefficient(b, radial_order, angle_order):
    """Coefficient of x^radial_order u^angle_order in (1+2ux+x^2)^(b/2)."""
    if angle_order > radial_order or (radial_order + angle_order) % 2:
        return Fraction(0)
    factors = (radial_order + angle_order) // 2
    exponent = Fraction(b, 2)
    choose_factors = Fraction(prod(exponent - i for i in range(factors)), factorial(factors))
    return choose_factors * comb(factors, angle_order) * 2 ** angle_order


def triple_product(rows):
    a, b, c = rows
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            + a[1] * (b[2] * c[0] - b[0] * c[2])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def determinant_slope(b, sign_of_cubic_term=1):
    rows = []
    derivatives = []
    for j in range(1, 4):
        value, slope, quadratic = [coefficient(b, j, k) for k in range(3)]
        if j == 3:
            slope *= sign_of_cubic_term
        rows.append((value, j * value, slope))
        derivatives.append((slope, j * slope, 2 * quadratic))
    return sum(triple_product(rows[:i] + [derivatives[i]] + rows[i + 1:])
               for i in range(3))


def main():
    # Row j has polynomial degree at most j in b, as does its derivative in u.
    # Seven distinct evaluations therefore certify the identity for all real b.
    for b in (-5, -2, 0, 1, 2, 3, 7):
        expected = Fraction(b ** 3 * (b - 2), 2)
        if determinant_slope(b) != expected:
            raise ValueError(f"collinear determinant slope mismatch at b={b}")
    if determinant_slope(-2, sign_of_cubic_term=-1) == determinant_slope(-2):
        raise ValueError("incorrect sign of the cubic Taylor coefficient escaped detection")
    print("PASS: polynomial identity for the collinear determinant slope, including exceptional powers")


if __name__ == "__main__":
    main()
