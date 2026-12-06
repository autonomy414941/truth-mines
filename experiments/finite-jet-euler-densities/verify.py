"""Exact certificates for the six-dimensional Euler density and its polarization."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import prod


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def pairing_terms(indices):
    if not indices:
        yield (), 1
        return
    for j in range(1, len(indices)):
        pair = (indices[0], indices[j])
        rest = indices[1:j] + indices[j + 1:]
        for suffix, sign in pairing_terms(rest):
            yield (pair,) + suffix, sign * (-1) ** (j - 1)


def witness_tensor(radius, relative_sign=1):
    def entry(i, j, a, b):
        return int((a, b) == (i, j)) - int((a, b) == (j, i))

    @cache
    def component(a, b, c, d):
        value = radius * (int(a == c and b == d) - int(a == d and b == c))
        for i, j in combinations(range(3), 2):
            def w(x, y):
                return entry(i, j, x, y) + relative_sign * entry(i + 3, j + 3, x, y)
            value += 2*w(a, b)*w(c, d) + w(a, c)*w(b, d) - w(a, d)*w(b, c)
        return value
    return component


def mixed_pfaffian(forms):
    dimension = 2 * len(forms)
    pairings = list(pairing_terms(tuple(range(dimension))))
    total = 0
    for left, sign_left in pairings:
        for right, sign_right in pairings:
            for reordered in permutations(right):
                total += sign_left * sign_right * prod(
                    form(*row, *col) for form, row, col in zip(forms, left, reordered)
                )
    return total


def determinant(columns):
    return sum(
        (-1) ** sum(i > j for i, j in combinations(order, 2))
        * prod(columns[j][i] for j, i in enumerate(order))
        for order in permutations(range(len(columns)))
    )


def plane_square(x, y):
    def w(a, b):
        return x[a] * y[b] - x[b] * y[a]

    def component(a, b, c, d):
        return w(a, b) * w(c, d)
    return component


def polarized_evaluation(columns):
    forms = [plane_square(x, y) for x, y in zip(columns[::2], columns[1::2])]
    # Polarization averages over the assignment of curvature tensors to the rows.
    # Multiply through by k! so that both sides are integers.
    return sum(mixed_pfaffian(assignment) for assignment in permutations(forms))


def main():
    expected = (-24, 144, 510, 1164)
    for radius, target in enumerate(expected):
        tensor = witness_tensor(radius)
        require(mixed_pfaffian([tensor] * 3) == target, "interpolation sample")
        require(15*radius**3 + 54*radius**2 + 99*radius - 24 == target, "cubic")
        parameter = Fraction(1, 1 + radius)
        old_polynomial = 5 + 3*parameter + 12*parameter**2 - 28*parameter**3
        require(3*(1 + radius)**3 * old_polynomial == target, "Bourguignon–Karcher rescaling")
    tensor = witness_tensor(Fraction(1, 5))
    for a, b, c, d in product(range(6), repeat=4):
        value = tensor(a, b, c, d)
        require(value == -tensor(b, a, c, d) == tensor(c, d, a, b), "curvature symmetries")
        require(value + tensor(a, c, d, b) + tensor(a, d, b, c) == 0, "Bianchi")
    for radius in (Fraction(1, 5), Fraction(21, 100)):
        tensor = witness_tensor(radius)
        require(tensor(0, 3, 0, 3) == radius, "mixed plane minimum")
        require(tensor(0, 1, 0, 1) == 3 + radius, "first summand maximum")
        require(mixed_pfaffian([tensor] * 3) == 15*radius**3 + 54*radius**2 + 99*radius - 24 < 0,
                "negative Pfaffian")
    require(Fraction(21, 321) == Fraction(7, 107) > Fraction(1, 16), "strict pinching")
    reverse = witness_tensor(0, relative_sign=-1)
    require(mixed_pfaffian([reverse] * 3) == 24, "relative sign control")

    for columns in (
        [(1, 2), (3, 5)],
        [(1, 0, 3, 0), (0, 1, 0, 2), (1, 1, 1, 1), (0, 1, 0, 3)],
        [(1, 0, 0, 1), (0, 1, 1, 0), (0, 0, 1, 2), (1, 1, 1, 1)],
        [[int(i == j) + int(i + 1 == j) for i in range(6)] for j in range(6)],
    ):
        square = determinant(columns)**2
        require(polarized_evaluation(columns) == square, "polarized Gram determinant")
        # Make the last column a combination across the first two different pairs.
        if len(columns) >= 4:
            dependent = columns[:-1] + [[a+b for a, b in zip(columns[0], columns[2])]]
            require(polarized_evaluation(dependent) == determinant(dependent) == 0, "dependent planes")
    print("PASS: curvature symmetries and Bianchi on all 1296 index tuples;")
    print("Pfaffian cubic, pinching, relative sign and polarized determinant controls.")


if __name__ == "__main__":
    main()
