"""Exact linear algebra and finite-group helpers for the orbit verifiers (standard library only)."""

from fractions import Fraction


def identity(size):
    return [[Fraction(int(i == j)) for j in range(size)] for i in range(size)]


def multiply(left, right):
    columns = list(zip(*right))
    return [[sum(a * b for a, b in zip(row, column)) for column in columns] for row in left]


def scale(matrix, factor):
    return [[factor * entry for entry in row] for row in matrix]


def subtract(left, right):
    return [[a - b for a, b in zip(row, other)] for row, other in zip(left, right)]


def trace(matrix):
    return sum(matrix[i][i] for i in range(len(matrix)))


def rank(matrix):
    """Rank of a rational matrix by Gaussian elimination in exact arithmetic."""
    rows = [[Fraction(entry) for entry in row] for row in matrix]
    result = 0
    for column in range(len(rows[0]) if rows else 0):
        pivot = next((r for r in range(result, len(rows)) if rows[r][column] != 0), None)
        if pivot is None:
            continue
        rows[result], rows[pivot] = rows[pivot], rows[result]
        lead = rows[result][column]
        for r in range(result + 1, len(rows)):
            if rows[r][column] != 0:
                factor = rows[r][column] / lead
                rows[r] = [a - factor * b for a, b in zip(rows[r], rows[result])]
        result += 1
    return result


def is_zero(matrix):
    return all(entry == 0 for row in matrix for entry in row)


def closure(generators, compose, key):
    """All products of the generators; elements are compared through key(element)."""
    elements = {}
    frontier = list(generators)
    for element in generators:
        elements[key(element)] = element
    while frontier:
        fresh = []
        for element in frontier:
            for generator in generators:
                product = compose(element, generator)
                if key(product) not in elements:
                    elements[key(product)] = product
                    fresh.append(product)
        frontier = fresh
    return list(elements.values())


def gram_of_class_function(elements, compose, inverse, value):
    """The matrix value(s^-1 t) over the group, as Fractions."""
    return [[Fraction(value(compose(inverse(s), t))) for t in elements] for s in elements]
