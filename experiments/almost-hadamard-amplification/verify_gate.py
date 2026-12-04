"""Check the four-dimensional phase selector coefficientwise over Z[z,z^-1]."""
from collections import Counter
from itertools import product


LABELS = list(product(range(2), repeat=2))


def phase(row, column):
    """Return sign and degree of twice the entry of H."""
    a, b = row
    c, d = column
    return (-1)**(a*c + b*d), b*c


def mask(row, column):
    a, b = row
    c, d = column
    return (-1)**(a+d) if b == c else 0


def coefficient_map(left, right, masked):
    """An entry of four times H* H or H* (H o R), as a Laurent polynomial."""
    coefficients = Counter()
    for row in LABELS:
        left_sign, left_degree = phase(row, left)
        right_sign, right_degree = phase(row, right)
        value = left_sign * right_sign
        if masked:
            value *= mask(row, right)
        coefficients[right_degree-left_degree] += value
    return {degree: value for degree, value in coefficients.items() if value}


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


for left, right in product(LABELS, repeat=2):
    unitarity = {0: 4} if left == right else {}
    require(coefficient_map(left, right, False) == unitarity, (left, right, "unitarity"))
    adjoint = {1-degree: value for degree, value in coefficient_map(right, left, True).items()}
    require(coefficient_map(left, right, True) == adjoint, (left, right, "phase"))

require(sum(mask(i, j)**2 for i, j in product(LABELS, repeat=2)) == 8, "mask norm")
print("4x4: 16 unitarity identities, 16 phase identities, squared mask norm 8.")
