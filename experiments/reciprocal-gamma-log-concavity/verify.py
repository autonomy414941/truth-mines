"""Exact Cauchy products, triangle moments, and a positive-zero bracket."""

from fractions import Fraction as Q
from math import comb, factorial


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def upper_triangle(u, v, m):
    """Integral over t+s>1, divided by Gamma(u-1) Gamma(v-1)."""
    if u == 1 or v == 1:
        return Q(0)
    total = Q(0)
    for i in range(u - 1):
        for j in range(v - 1):
            beta = Q(factorial(i) * factorial(j), factorial(i + j + 1))
            total += ((-1) ** (i + j) * comb(u - 2, i) * comb(v - 2, j)
                      * beta / (m + i + j + 2))
    return total / (factorial(u - 2) * factorial(v - 2))


def integer_product(u, v, m):
    return sum(Q(1, factorial(u + k - 1) * factorial(v + m - k - 1))
               for k in range(m + 1))


def reciprocals(u, degree):
    """Gamma(u)/Gamma(u+k) for rational u>0."""
    table = [Q(1)]
    for k in range(degree):
        table.append(table[-1] / (u + k))
    return table


def product_term(left, right, m, weights):
    return sum(weights[k] * weights[m - k] * left[k] * right[m - k]
               for k in range(m + 1))


def sum_enclosure(u, x, degree):
    """A rational interval for Gamma(u) F_u(x), with unit weights."""
    term = total = Q(1)
    for k in range(degree):
        term *= x / (u + k)
        total += term
    ratio = x / (u + degree)
    require(0 < ratio < 1, "Tail ratio outside (0,1)")
    return total, total + term * ratio / (1 - ratio)


def main():
    moments = 0
    for a in (1, 2, 3):
        for alpha in (1, 2, 3):
            for beta in (1, 2):
                b, c, d = a + alpha, a + beta, a + alpha + beta
                for m in range(10):
                    direct = integer_product(b, c, m) - integer_product(a, d, m)
                    integral = upper_triangle(b, c, m) - upper_triangle(a, d, m)
                    require(integral == factorial(m) * direct > 0,
                            f"Triangle normalization at {(a, b, c, d, m)}")
                    moments += 1

    # For a pair (u,2-u), pi/(Gamma(u) Gamma(2-u)) = sin(pi u)/(1-u).
    # These mixed signs occur for the two triangle kernels on the same row.
    degree = 50
    a, b, c, d = Q(1, 6), Q(1, 2), Q(3, 2), Q(11, 6)
    outer_left, inner_left, inner_right, outer_right = [
        reciprocals(u, degree) for u in (a, b, c, d)]
    unit = [1] * (degree + 1)
    triangular = [max(0, min(k - 2, 16 - k)) for k in range(degree + 1)]
    for weights in (unit, triangular):
        for m in range(degree + 1):
            value = (2 * product_term(inner_left, inner_right, m, weights)
                     - Q(3, 5) * product_term(outer_left, outer_right, m, weights))
            supported = any(weights[k] * weights[m - k] for k in range(m + 1))
            require(value > 0 if supported else value == 0, f"Mixed region at {m}")

    half, three_halves, five_halves = [
        reciprocals(Q(num, 2), degree) for num in (1, 3, 5)]
    for m in range(degree + 1):
        half_integer = (4 * product_term(three_halves, three_halves, m, unit)
                        - Q(4, 3) * product_term(half, five_halves, m, unit))
        require(half_integer > 0, f"Half-integer gamma recurrence at {m}")

    # With parameter sum one, Euler reflection gives the two factors 1 and 1/2.
    outer_right = reciprocals(Q(5, 6), degree)
    signs = []
    for m in range(degree + 1):
        value = (product_term(inner_left, inner_left, m, unit)
                 - Q(1, 2) * product_term(outer_left, outer_right, m, unit))
        signs.append((value > 0) - (value < 0))
    require(signs[0] == 1 and signs[-1] == -1 and signs == sorted(signs, reverse=True),
            "Forbidden-region coefficient signs")

    # A finite truncation has the same first negative term and a positive last term.
    n = signs.index(-1)
    require(n == 43, "First negative coefficient in the reflection example")
    last = inner_left[n] ** 2 - outer_left[n] * outer_right[n] / 2
    require(last > 0, "Single crossing is specific to unit weights")

    for x, sign in ((1, 1), (64, -1)):
        al, au = sum_enclosure(a, x, 300)
        bl, bu = sum_enclosure(b, x, 300)
        dl, du = sum_enclosure(Q(5, 6), x, 300)
        lower, upper = bl * bl - au * du / 2, bu * bu - al * dl / 2
        require(lower > 0 if sign > 0 else upper < 0, f"Function bracket at {x}")

    # Removing log-concavity admits a negative coefficient even for d=3.
    h = (1, Q(1, 4), Q(1, 4), Q(1, 4), 1)
    p, q, r = (reciprocals(u, 4) for u in (1, 2, 3))
    control = product_term(q, q, 4, h) - product_term(p, r, 4, h) / 2
    require(control == Q(-11, 2304), "Log-concavity hypothesis control")
    print(f"{moments} triangle identities, {2 * (degree + 1)} mixed-region support checks, "
          f"{degree + 1} half-integer coefficients.")
    print(f"First negative degree {n}. Truncation positive again at degree {2 * n}. "
          f"Positive zero in (1,64). "
          f"Non-log-concave degree-four control {control}.")


if __name__ == "__main__":
    main()
