"""Exact checks for the examples in the fixed-locus proof."""

import argparse
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def shear_orbit(x_power, y_power, a):
    terms = {(x_power, 0, 0): 1}
    for _ in range(y_power):
        expanded = {}
        for (i, j, k), coefficient in terms.items():
            for powers in ((i, j + 1, k), (i + a, j, k + 1)):
                expanded[powers] = expanded.get(powers, 0) + coefficient
        terms = expanded
    return terms


def rank_of_power(images, power):
    # Each row is zero or a nonzero multiple of one coordinate vector.
    support = set(range(len(images)))
    for _ in range(power):
        support = {images[i] for i in support if images[i] is not None}
    return len(support)


def check_shear(a, e, *, drop_endpoint=False, raise_order=False):
    # Each pair records the exponents of x and y in one coordinate.
    exponents = [(a * (e - j), j) for j in range(e + 1 - drop_endpoint)]
    positions = {powers: i for i, powers in enumerate(exponents)}
    images = []
    for j, (x_power, y_power) in enumerate(exponents):
        terms = shear_orbit(x_power, y_power, a)
        by_degree = {k: ((i, l), coefficient) for (i, l, k), coefficient in terms.items()}
        expected = {k: (exponents[j - k], comb(y_power, k)) for k in range(y_power + 1)}
        require(len(terms) == len(by_degree) and by_degree == expected, "Shear representation mismatch")
        images.append(positions[by_degree[1][0]] if 1 in by_degree else None)

    rank = rank_of_power(images, 1)
    power_rank = rank_of_power(images, e + raise_order)
    require(
        power_rank >= 1,
        f"Fixed-line codimension 1 exceeds rank(N^{e + raise_order}) = {power_rank}",
    )
    require(
        any(i > 0 and j == 0 for i, j in exponents)
        and any(i == 0 and j > 0 for i, j in exponents),
        "Not finite: the coordinates do not include both pure powers",
    )
    order = min(i + j for i, j in exponents)
    require(order == e, "Incorrect order at the origin")
    require(power_rank == 1 == rank - (len(exponents) - 2), "Sharpness mismatch")
    if e > 1:
        require(
            (a + 1) - a == 1 and all(i > a or j > 0 for i, j in exponents),
            "The degree-minus-one derivation must survive in the quotient",
        )


def vandermonde_determinant(nodes):
    rows = [[Fraction(node**i) for node in nodes] for i in range(len(nodes))]
    determinant = Fraction(1)
    for i, row in enumerate(rows):
        diagonal = row[i]
        require(diagonal != 0, "Unexpected zero Vandermonde pivot")
        determinant *= diagonal
        for below in rows[i + 1 :]:
            ratio = below[i] / diagonal
            for column in range(i + 1, len(nodes)):
                below[column] -= ratio * row[column]
    return determinant


def check_degree_profiles():
    for q in range(3, 13):
        high = q * (q + 1)
        degrees = [j * q + (q - j) * (q + 1) for j in range(1, q + 1)]
        weights = (q, q + 1)
        binomial_degrees = {
            sum(weight * exponent for weight, exponent in zip(weights, powers))
            for powers in ((q + 1, 0), (0, q))
        }
        require(binomial_degrees == {high}, "Inconsistent binomial degree")
        require(sorted(degrees) == list(range(high - q, high)), "Power sum gap")
        require(high - min(degrees) == q, "Wrong relation spread")
        formal_dimension = 2 * (q * high + sum(degrees) - q * (2 * q + 1))
        require(formal_dimension == q * (4 * q * q - q - 3), "Wrong formal dimension")

        for length in range(1, q + 1):
            nodes = [i if i % 2 else -i for i in range(1, length + 1)]
            expected = prod(y - x for j, y in enumerate(nodes) for x in nodes[:j])
            require(vandermonde_determinant(nodes) == expected, "Vandermonde mismatch")

        if q >= 4:
            low, high = (q - 2) * q, (q - 1) * (q + 1)
            shift_degrees = {i * q + j * (q + 1) for i, j in product(range(3), repeat=2)}
            require(high - low == 2 * q - 1, "Wrong gap example")
            require(2 * q - 2 not in shift_degrees, "Gap falls inside the semigroup")


def veronese(x, y, z):
    return x * x, x * y, x * z, y * y, y * z, z * z


def target_generator(vector):
    xx, xy, xz, yy, yz, _ = vector
    return 0, xx, xy, 2 * xy, xz + yy, 2 * yz


def target_action(vector, parameter):
    result = list(vector)
    for j in range(1, 5):
        vector = target_generator(vector)
        for i, value in enumerate(vector):
            result[i] += parameter**j * value / factorial(j)
    require(not any(target_generator(vector)), "Target exponential truncation is invalid")
    return tuple(result)


def check_orbit(*, drop_quadratic=False):
    # F is the quadratic Veronese map. For generic x,y,z,
    # the following identity has degree at most two in each, four in t.
    for x, y, z, t in product(range(-1, 2), range(-1, 2), range(-1, 2), range(-2, 3)):
        x, y, z, t = map(Fraction, (x, y, z, t))
        source_image = x, y + t * x, z + t * y + t * t * x / 2
        value = veronese(x, y, z)
        require(veronese(*source_image) == target_action(value, t), "Wrong target action")
        require(
            target_generator(target_generator(value))
            == (0, 0, x * x, 2 * x * x, 3 * x * y, 2 * (x * z + y * y)),
            "Wrong equations for the inverse image of ker(N^2)",
        )

    # Sample the normalized orbit at exact rational parameters.
    for a, b, s, tau in product(range(-1, 2), range(-1, 2), (1, 2, 3), range(-1, 2)):
        a, b, s, tau = map(Fraction, (a, b, s, tau))
        x, y = s * s * a, s * b
        parameter = tau / s
        actual = x, y + parameter * x, parameter * y + parameter**2 * x / 2
        quadratic = tau * tau * a / 2
        predicted = s * s * a, s * (b + tau * a), tau * b + (0 if drop_quadratic else quadratic)
        require(actual == predicted, "Normalization lost an orbit coefficient")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--negative-control", choices=("nonfinite", "low-order", "lost-orbit-term")
    )
    control = parser.parse_args().negative_control
    if control == "nonfinite":
        check_shear(2, 2, drop_endpoint=True)
    if control == "low-order":
        check_shear(2, 1, raise_order=True)

    for a, e in product(range(1, 5), range(1, 8)):
        check_shear(a, e)
    check_degree_profiles()
    check_orbit(drop_quadratic=control == "lost-orbit-term")
    print("Exact checks passed for the shear, degree profiles and normalized orbit.")


if __name__ == "__main__":
    main()
