"""Exact coefficient identity, good reduction point counts, and Galois certificate."""

from itertools import permutations, product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def delta(q, a, b, c, d):
    return (c + q * a) ** 2 + a * a * (q * a * a - 2 * q * b - d - 2 * q * q)


def multiply(left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] += a * b
    return coefficients


def polynomial_product(factors):
    value = [1]
    for factor in factors:
        value = multiply(value, factor)
    return value


def determinant(matrix):
    value = 0
    for columns in permutations(range(len(matrix))):
        inversions = sum(a > b for i, a in enumerate(columns) for b in columns[i + 1:])
        value += (-1) ** inversions * prod(row[j] for row, j in zip(matrix, columns))
    return value


def check_resultant():
    # A polynomial of degree <= 4 in each trace and <= 3 in q is fixed by this grid.
    for q in (1, 2, 3, 4):
        for traces in product(range(-2, 3), repeat=4):
            i, j, k, l = traces
            u, v = -i * j, q * (i * i + j * j - 4 * q)
            s, t = -k * l, q * (k * k + l * l - 4 * q)
            sylvester = [(1, u, v, 0), (0, 1, u, v), (1, s, t, 0), (0, 1, s, t)]
            coefficients = polynomial_product([[1, -x, q] for x in traces])
            require(determinant(sylvester) == q * delta(q, *coefficients[1:5]),
                    f"resultant disagrees at {q}, {traces}")
    for q in (1, 2, 9):
        for trace in range(-5, 6):
            coefficients = multiply([1, -trace, q], [1, 0, 0, -q * trace, 0, 0, q**3])
            require(delta(q, *coefficients[1:5]) == 0, "cubic component")
    require(delta(1, 0, 0, 1, 0) == 1, "zero-trace negative control")
    # The unsigned tensor swap has eigenvalues 1,4,2,-2 on two binary factors.
    swap_roots = [a * b for a in (1, 4, 2, -2) for b in (1, 2)]
    swap = polynomial_product([[1, -x] for x in swap_roots])
    require(delta(8, *swap[1:5]) != 0, "transposition mistaken for arithmetic component")


def trim(poly):
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def remainder(dividend, divisor, prime):
    value = trim([x % prime for x in dividend])
    inverse = pow(divisor[-1], -1, prime)
    while len(value) >= len(divisor):
        shift = len(value) - len(divisor)
        scale = value[-1] * inverse
        for i, coefficient in enumerate(divisor):
            value[i + shift] = (value[i + shift] - scale * coefficient) % prime
        value = trim(value)
    return value


def irreducible(poly, prime):
    # Trial division by every possible monic factor of sufficiently small degree.
    for degree in range(1, (len(poly) - 1) // 2 + 1):
        for lower in product(range(prime), repeat=degree):
            if not remainder(poly, [*lower, 1], prime):
                return False
    return True


def check_genus_four_reduction(equation, prime):
    reduced = trim([x % prime for x in equation])
    require(len(reduced) in (10, 11), f"genus-four degree modulo {prime}")
    derivative = trim([i * a % prime for i, a in enumerate(reduced) if i])
    while derivative:
        reduced, derivative = derivative, remainder(reduced, derivative, prime)
    require(len(reduced) == 1, f"smooth reduction modulo {prime}")


def count_curve(equation, modulus, prime):
    degree = len(modulus) - 1
    require(irreducible(modulus, prime), "extension modulus must be irreducible")
    elements = list(product(range(prime), repeat=degree))

    def reduce(value):
        reduced = remainder(value, modulus, prime)
        return tuple(reduced + [0] * (degree - len(reduced)))

    square_counts = {}
    for y in elements:
        square = reduce(multiply(y, y))
        square_counts[square] = square_counts.get(square, 0) + 1
    equation = trim([a % prime for a in equation])
    # Infinity on an even-degree model is given by y^2 = leading coefficient.
    points = 1 if len(equation) % 2 == 0 else square_counts.get(reduce([equation[-1]]), 0)
    for x in elements:
        value = (0,) * degree
        for coefficient in reversed(equation):
            next_value = multiply(value, x)
            next_value[0] += coefficient
            value = reduce(next_value)
        points += square_counts.get(value, 0)
    return points


def initial_coefficients(prime, counts):
    powers = [prime**i + 1 - n for i, n in enumerate(counts, start=1)]
    leading = [1]
    for i in range(1, len(powers) + 1):
        numerator = -sum(a * t for a, t in zip(reversed(leading), powers))
        require(numerator % i == 0, "Newton divisibility")
        leading.append(numerator // i)
    return leading


def frobenius_coefficients(prime, counts):
    leading = initial_coefficients(prime, counts)
    _, a, b, c, _ = leading
    return leading + [prime * c, prime**2 * b, prime**3 * a, prime**4]


def check_shimura_fiber():
    # Equation (1.1) at t=2, after replacing y by 8y.
    t = 2
    equation = [t * a for a in (
        0, -28 * 64 * t**4, 0, 108 * 64 * t**3, 84 * 64 * t**3,
        -189 * 32 * t**2, -189 * 64 * t**2, -84 * 64 * t**2 - 189 * 16 * t,
        -189 * 16 * t, -567, 64 * t - 108,
    )]
    for prime in (5, 11, 13):
        check_genus_four_reduction(equation, prime)
    moduli = [[0, 1], [1, 1, 1], [1, 0, 1, 1], [1, 0, 1, 1, 1]]
    counts = [count_curve(equation, modulus, 5) for modulus in moduli]
    require(counts == [4, 32, 118, 640], f"inert prime counts {counts}")
    predicted = multiply([1, -2, 5], [1, 0, 0, -10, 0, 0, 125])
    require(frobenius_coefficients(5, counts) == predicted, "inert prime factorization")
    moduli = [[0, 1], [1, 0, 1], [1, 0, 4, 1], [1, 0, 0, 4, 1]]
    counts = [count_curve(equation, modulus, 11) for modulus in moduli]
    require(counts == [9, 135, 1305, 14715], f"second inert prime counts {counts}")
    predicted = multiply([1, -3, 11], [1, 0, 0, -33, 0, 0, 1331])
    require(frobenius_coefficients(11, counts) == predicted, "second inert prime factorization")
    counts = [count_curve(equation, modulus, 13) for modulus in [[0, 1], [1, 3, 1]]]
    require(counts == [15, 199], f"split prime counts {counts}")
    require(initial_coefficients(13, counts) == [1, 1, 15], "split prime negative control")


def check_curve():
    # Ascending coefficients in the finite-field arithmetic.
    f = [7, 7, 6, -14, -10, 10, -10, 2, -10, 1]
    mod_two = [x % 2 for x in f]
    require(irreducible(mod_two, 2), "degree-nine certificate modulo two")
    factors = [[2, 0, 1], [1, 1, 0, 0, 0, 0, 0, 1]]
    require(all(irreducible(g, 5) for g in factors), "factor degrees modulo five")
    require([x % 5 for x in polynomial_product(factors)] == [x % 5 for x in f],
            "factorization modulo five")
    check_genus_four_reduction(f, 3)
    moduli = [[0, 1], [1, 0, 1], [2, 2, 0, 1], [2, 1, 0, 0, 1]]
    counts = [count_curve(f, modulus, 3) for modulus in moduli]
    require(counts == [7, 13, 28, 109], f"point counts {counts}")
    coefficients = frobenius_coefficients(3, counts)
    a, b, c, d = coefficients[1:5]
    factors = [[1, 0, 3], [1, 0, 0, 0, 9], [1, 3, 3]]
    require(coefficients == polynomial_product(factors), "supersingular factorization")
    # Exact integer polynomial division of T^24 - 3^12 by the degree-eight polynomial.
    value = [-3**12] + [0] * 23 + [1]
    while len(value) >= len(coefficients):
        shift = len(value) - len(coefficients)
        scale = value[-1]
        for i, coefficient in enumerate(reversed(coefficients)):
            value[shift + i] -= scale * coefficient
        value = trim(value)
    require(not value, "single Frobenius eigenvalue after extension of degree 24")
    require(delta(3, a, b, c, d) == -81, "rank-one certificate")
    scalar = polynomial_product([[1, -3**12]] * 8)
    require(delta(3**24, *scalar[1:5]) == 0, "base-extension negative control")


if __name__ == "__main__":
    check_resultant()
    check_curve()
    check_shimura_fiber()
    print("PASS: resultant identity, cubic shapes, Galois factors, point counts, rank-one witness, Shimura fiber and negative controls")
