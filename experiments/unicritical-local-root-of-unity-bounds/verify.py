"""Replay exact instances of the local valuation and rescaling arguments."""

from fractions import Fraction
from math import comb


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def order(integer, prime):
    if not integer:
        return float("inf")
    value = 0
    while integer % prime == 0:
        integer //= prime
        value += 1
    return value


def envelope(degree, prime, ramification, separation):
    exponent = order(degree, prime)
    return min(
        prime**i * separation + (exponent - i) * ramification
        for i in range(exponent + 1)
    )


def check_binomial_identity():
    count = 0
    for prime in (2, 3, 5, 7, 11):
        for degree in range(2, 101):
            orders = [order(comb(degree, j), prime) for j in range(1, degree + 1)]
            for ramification in range(1, 10):
                for separation in range(9):
                    direct = min(
                        power * ramification + j * separation
                        for j, power in enumerate(orders, start=1)
                    )
                    repeated = separation
                    for _ in range(order(degree, prime)):
                        repeated = min(prime * repeated, repeated + ramification)
                    expected = envelope(degree, prime, ramification, separation)
                    require(
                        direct == repeated == expected,
                        f"Binomial identity fails at {prime, degree, ramification, separation}",
                    )
                    count += 1
    return count


def multiply(left, right, relation):
    width = len(left)
    product = [0] * width
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            wrap, degree = divmod(i + j, width)
            product[degree] += x * y * relation**wrap
    return tuple(product)


def power(base, exponent, relation):
    result = (1,) + (0,) * (len(base) - 1)
    while exponent:
        if exponent % 2:
            result = multiply(result, base, relation)
        exponent //= 2
        base = multiply(base, base, relation)
    return result


def valuation(element, prime):
    # The summands have different valuations modulo the ramification index.
    return min(
        len(element) * (order(Fraction(c).numerator, prime)
                        - order(Fraction(c).denominator, prime)) + j
        for j, c in enumerate(element)
    )


def primitive_part(element):
    return (element[0] - 1, *element[1:])


def check_ramified_units():
    count = 0
    # In these Eisenstein extensions pi^e = p. A primitive p-th root
    # would require z^(p-1) = -1 over F_p at the tied valuation.
    cases = (
        (3, 2, (3, 5, 9, 15, 21, 27)),
        (3, 4, (3, 5, 9, 15, 21, 27)),
        (5, 4, (3, 5, 15, 25, 35)),
    )
    for prime, ramification, degrees in cases:
        for separation in range(10):
            for digit in (1, 2, prime + 1, 2 * prime - 1):
                wrap, j = divmod(separation, ramification)
                t = [1] + [0] * (ramification - 1)
                t[j] += digit * prime**wrap
                if valuation(t, prime) != 0:
                    continue
                require(
                    valuation(primitive_part(t), prime) == separation,
                    "Sample unit has a different separation",
                )
                for degree in degrees:
                    direct = valuation(primitive_part(power(t, degree, prime)), prime)
                    require(
                        direct == envelope(degree, prime, ramification, separation),
                        f"Ramified valuation fails at {prime, ramification, degree, t}",
                    )
                    count += 1
    return count


def check_controls():
    # Q_3(pi), pi^2 = -3, contains the primitive cube root (-1+pi)/2.
    cube_root = (Fraction(-1, 2), Fraction(1, 2))
    predicted = envelope(3, 3, 2, 1)
    actual = valuation(primitive_part(power(cube_root, 3, -3)), 3)
    require(
        valuation(primitive_part(cube_root), 3) == 1
        and predicted == 3 and actual == float("inf"),
        "Root-of-unity control did not force cancellation",
    )

    # In Q_3(pi) with pi^4 = 3, choose f = A*x^9 + (z - A*z^9).
    # Both choices have M = -v(A) - 8*v(z) = 8. The second has b < 0.
    for leading, center in ((0, -1), (16, -3)):
        boundary = center + 2
        for radius, expected in ((boundary - 1, -2), (boundary, 0)):
            values = []
            for j in range(1, 10):
                exponent = leading + center * (9 - j) + (j - 1) * radius
                wrap, index = divmod(exponent, 4)
                coefficient = [0] * 4
                coefficient[index] = comb(9, j) * Fraction(3) ** wrap
                values.append(valuation(coefficient, 3))
            require(
                min(values) == expected,
                f"Unexpected disc valuation at v(A)={leading}, b={radius}",
            )

    # H(X)=-X over Q_2 has E(X)=-2X and a period-two point.
    # Here the nonconstant part is divisible by 2^e, with e=1.
    x = 1
    image = -x
    require(
        order(image - x, 2) == 1 and image != x and -image == x,
        "Equality of k and e did not permit a periodic displacement",
    )


def main():
    binomial_count = check_binomial_identity()
    unit_count = check_ramified_units()
    check_controls()
    print(f"Verified {binomial_count} binomial identities and {unit_count} ramified powers.")
    print("Reproduced all three negative controls.")


if __name__ == "__main__":
    main()
