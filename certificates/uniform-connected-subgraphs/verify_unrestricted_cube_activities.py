"""Check an exact Gram certificate for the skew edge pair of the cube."""

from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import sys

from verify_cube_forests import EDGES, rayleigh_coefficients, two_component_square


CERTIFICATE = Path(__file__).with_name("cube-skew-gram.jsonl")


def digits(index, width):
    if type(index) is not int or index < 0 or index >= 3**width:
        raise ValueError("Monomial index outside the background variables")
    return tuple(index // 3**j % 3 for j in range(width))


def positive_definite(rank, triangle):
    """Check positivity of the leading principal minors by Bareiss elimination."""
    matrix = [[0] * rank for _ in range(rank)]
    for (i, j), value in zip(combinations_with_replacement(range(rank), 2), triangle):
        matrix[i][j] = value

    previous = 1
    for k in range(rank):
        pivot = matrix[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, rank):
            for j in range(i, rank):
                numerator = pivot * matrix[i][j] - matrix[k][i] * matrix[k][j]
                matrix[i][j], remainder = divmod(numerator, previous)
                if remainder:
                    raise ValueError("Nonexact Bareiss division")
        previous = pivot
    return True


def subtract_block(residual, width, degree, mask, polynomials, triangle):
    rank = len(polynomials)
    mask_digits = digits(mask, width)
    if (
        type(degree) is not int
        or not 7 <= degree <= 11
        or max(mask_digits) > 1
        or not rank
        or len(triangle) != rank * (rank + 1) // 2
        or any(type(value) is not int for value in triangle)
    ):
        raise ValueError("Invalid Gram block")

    for polynomial in polynomials:
        if not polynomial:
            raise ValueError("Empty entry in a Gram vector")
        for index, coefficient in polynomial:
            powers = digits(index, width)
            if (
                type(coefficient) is not int
                or max(powers) > 1
                or any(a and b for a, b in zip(powers, mask_digits))
                or 2 * sum(powers) + sum(mask_digits) != degree
            ):
                raise ValueError("Gram monomial has invalid support or degree")
    if not positive_definite(rank, triangle):
        raise ValueError("Gram matrix is not positive definite")

    for (i, j), value in zip(combinations_with_replacement(range(rank), 2), triangle):
        weight = value if i == j else 2 * value
        for (p, a), (q, b) in product(polynomials[i], polynomials[j]):
            residual[mask + p + q] -= weight * a * b


def verify(certificate):
    marks = ((0, 1), (2, 6))
    background = tuple(edge for edge in EDGES if edge not in marks)
    width = len(background)
    raw = rayleigh_coefficients(marks, background)
    square = two_component_square(marks, background)
    degrees = [sum(digits(index, width)) for index in range(len(raw))]
    if any(
        value != (raw[index] if degrees[index] == 12 else 0)
        for index, value in enumerate(square)
    ):
        raise ValueError("The spanning-tree square does not match degree twelve")

    counts = {degree: 0 for degree in range(7, 12)}
    with certificate.open() as stream:
        scale = json.loads(next(stream))
        if type(scale) is not int or scale <= 0:
            raise ValueError("Invalid Gram matrix scale")
        residual = [scale * (value - square[i]) for i, value in enumerate(raw)]
        for line, record in enumerate(stream, 2):
            degree, *block = json.loads(record)
            try:
                subtract_block(residual, width, degree, *block)
            except ValueError as error:
                raise ValueError(f"Gram block on line {line}: {error}") from error
            counts[degree] += 1

    if any(value < 0 for value in residual):
        raise ValueError("The remaining polynomial has a negative coefficient")
    if not any(value > 0 and degree == 4 for value, degree in zip(residual, degrees)):
        raise ValueError("The remaining polynomial has no positive degree-four term")
    return counts


if __name__ == "__main__":
    certificate_path = Path(sys.argv[1]) if len(sys.argv) > 1 else CERTIFICATE
    counts = verify(certificate_path)
    for degree, count in counts.items():
        print(f"Degree {degree}: verified {count} Gram blocks")
    print("Verified strict positivity of the skew Rayleigh difference")
