"""Certify the sign of the Bergman kernel variation with integer intervals."""

from fractions import Fraction
from math import comb, isqrt


SCALE = 1 << 46
ONE = (SCALE, SCALE)
ZERO = (0, 0)


def product(x, y):
    products = [a * b for a in x for b in y]
    return min(products) // SCALE, -(-max(products) // SCALE)


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def minus(x, y):
    return x[0] - y[1], x[1] - y[0]


def square_root(x):
    return isqrt(x[0] * SCALE), isqrt(x[1] * SCALE) + 1


def divide_positive(x, y):
    assert y[0] > 0
    reciprocal = (SCALE**2 // y[1], (SCALE**2 + y[0] - 1) // y[0])
    return product(x, reciprocal)


def bounds(cutoff, cells):
    threshold = (cutoff, cutoff)
    width, remainder = divmod(cutoff, cells)
    assert remainder == 0
    total = ZERO
    for j in range(cells):
        r = (j * width, (j + 1) * width)
        r_squared = product(r, r)
        distance = minus(threshold, r)
        weight = product(square_root(product(r, distance)), distance)
        weight = product(weight, minus(ONE, r))

        # Re((1-ir)^10) divided by (1+r^2)^8.
        numerator = ZERO
        for k in reversed(range(6)):
            coefficient = (-1)**k * comb(10, 2 * k) * SCALE
            numerator = plus(product(numerator, r_squared), (coefficient, coefficient))
        denominator = plus(ONE, r_squared)
        for _ in range(3):
            denominator = product(denominator, denominator)

        value = product(weight, divide_positive(numerator, denominator))
        total = plus(total, product(value, (width, width)))
    return total


def explicit_error_bound():
    root_e = Fraction(1, 2**128)
    e = root_e**2
    u = 2**18
    cap_error = 8 * u * (2**26 * e * u**4 + 2**31 * root_e * u)
    return Fraction(1, 2**18) + cap_error + 2**34 * root_e


if __name__ == "__main__":
    negative = bounds(3 * SCALE // 4, 1024)
    positive = bounds(SCALE // 4, 1024)
    print("I(3/4) numerator bounds:", *negative, "at denominator", SCALE)
    print("I(1/4) numerator bounds:", *positive, "at denominator", SCALE)
    assert Fraction(negative[1], SCALE) < Fraction(-1, 250)
    assert Fraction(positive[0], SCALE) > Fraction(1, 1000)

    error = explicit_error_bound()
    print("Absolute scaled error at e=2^-256 is at most", error)
    assert error < Fraction(1, 16)
    assert 96 * Fraction(negative[1], SCALE) + error < 0
