"""Exact residue classes of critical portraits and rational power series inversion."""

from fractions import Fraction
from math import comb, factorial


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


# An integer's bits are the coefficients of a polynomial over F_2.
def polynomial_division(a, b):
    require(b != 0, "polynomial division by zero")
    quotient = 0
    while a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        quotient ^= 1 << shift
        a ^= b << shift
    return quotient, a


def gcd(a, b):
    while b:
        a, b = b, polynomial_division(a, b)[1]
    return a


def multiply(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def frobenius_power(poly, degree):
    return sum(1 << (degree * i) for i in range(poly.bit_length()) if (poly >> i) & 1)


def derivative(poly):
    return sum(1 << (i - 1) for i in range(1, poly.bit_length(), 2) if (poly >> i) & 1)


def residue_check(degree, max_period):
    exact = {}
    orbit = 0
    product = 1
    for period in range(1, max_period + 1):
        orbit = frobenius_power(orbit, degree) ^ 2
        product = multiply(product, orbit)
        factor = orbit
        for divisor, previous in exact.items():
            if period % divisor == 0:
                factor, remainder = polynomial_division(factor, previous)
                require(remainder == 0, "portrait divisor")
        exact[period] = factor
        require(factor.bit_length() > 1 and derivative(orbit) == 1, "separable period locus")
        require(gcd(factor, derivative(product)) == 1, "product jet on exact period locus")
        # At a smaller period, the product has multiple vanishing orbit factors.
        if period > 1:
            require(gcd(exact[1], derivative(product)) == exact[1], "imprimitive control")


def multiply_series(left, right, order):
    out = [Fraction(0)] * (order + 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right[:order + 1 - i]):
            out[i + j] += a * b
    return out


def center_coefficients(n, alpha, ell, order):
    """Invert t=(z/alpha+2*z^2)(1+ell*z)^n by naive coefficient substitution."""
    multiplier = [comb(n, j) * ell**j for j in range(min(n, order) + 1)]
    equation = multiply_series([0, 1 / alpha, 2], multiplier, order)
    z = [Fraction(0)] * (order + 1)
    for degree in range(1, order + 1):
        power = [Fraction(1)]
        known = Fraction(0)
        for j in range(1, degree + 1):
            power = multiply_series(power, z[:degree + 1], degree)
            known += equation[j] * power[degree]
        z[degree] = alpha * (int(degree == 1) - known)
    return z


def differences(values):
    return [right - left for left, right in zip(values, values[1:])]


def leading_check():
    order = 8
    alpha, ell = Fraction(3, 2), Fraction(-2, 3)
    rows = [center_coefficients(n, alpha, ell, order) for n in range(order + 2)]
    for degree in range(1, order + 1):
        j = degree - 1
        values = [row[degree] for row in rows]
        for _ in range(j):
            values = differences(values)
        coefficient = values[0] / factorial(j)
        predicted = Fraction((-1)**j * degree**j, factorial(degree)) * alpha**degree * ell**j
        require(all(x == values[0] for x in values), "excess polynomial degree")
        require(coefficient == predicted, "leading drift coefficient")
    require(rows[0][2] == -2 * alpha**3, "inverse-germ quadratic term")
    require(rows[1][2] != rows[0][2], "constant multiplier substitution")
    require(rows[1][2] != rows[0][2] + alpha**2 * ell, "reversed displacement")


def main():
    for degree, max_period in ((2, 10), (4, 5), (8, 4)):
        residue_check(degree, max_period)
    leading_check()
    print("PASS: exact characteristic-two period loci, imprimitive control, inverse-series coefficients through degree eight and sign controls.")


if __name__ == "__main__":
    main()
