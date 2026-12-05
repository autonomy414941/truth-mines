"""Exact characteristic-polynomial and Green function identities for periodic Laurent matrices."""

from fractions import Fraction as F
from math import gcd


def determinant(matrix):
    rows = [list(row) for row in matrix]
    value = F(1)
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col]), None)
        if pivot is None:
            return F(0)
        if pivot != col:
            rows[col], rows[pivot] = rows[pivot], rows[col]
            value = -value
        entry = rows[col][col]
        value *= entry
        for i in range(col + 1, len(rows)):
            ratio = rows[i][col] / entry
            for j in range(col + 1, len(rows)):
                rows[i][j] -= ratio * rows[col][j]
    return value


def shifted_ring(n, backward, x):
    # xI - a(S), with S the cyclic forward shift.
    rows = [[F(0)] * n for _ in range(n)]
    for j in range(n):
        rows[j][j] += x
        rows[(j + 1) % n][j] -= 1
        rows[(j - 1) % n][j] -= backward
    return rows


def path_polynomial(degree, backward, x):
    previous, current = F(0), F(1)
    for _ in range(degree):
        previous, current = current, x * current - backward * previous
    return current


def equal(actual, expected, label):
    if actual != expected:
        raise ArithmeticError(f"{label}: got {actual}, expected {expected}")


def polynomial_checks(n):
    backward, h, b = F(1, 4), F(9, 8), F(1, 2)
    # Each side has degree at most n, hence these are polynomial identities.
    for j in range(n + 1):
        x = F(j - 2, 3)
        ellipse = shifted_ring(n, backward, x)
        for neighbor in (0, 2):
            ellipse[1][neighbor] = ellipse[neighbor][1] = F(0)
        ellipse[1][1] -= h
        equal(determinant(ellipse), (x - h) * path_polynomial(n - 1, backward, x),
              ("isolated site", n, x))

        single_site = shifted_ring(n, F(0), x)
        single_site[0][0] -= b
        equal(determinant(single_site), x ** n - b * x ** (n - 1) - 1,
              ("diagonal defect with intact cycle", n, x))
        single_site[1][0] += 1
        equal(determinant(single_site), (x - b) * x ** (n - 1), ("severed bond", n, x))

        # Cutting one edge of S^2 kills one of gcd(n, 2) directed cycles.
        stride_two = [[F(0)] * n for _ in range(n)]
        for col in range(n):
            stride_two[col][col] = x
            if col != 0:
                stride_two[(col + 2) % n][col] -= 1
        expected = x ** n if n % 2 else x ** (n // 2) * (x ** (n // 2) - 1)
        equal(determinant(stride_two), expected, ("parity cancellation", n, x))

    open_chain = shifted_ring(n, backward, h)
    open_chain[0][n - 1] = open_chain[n - 1][0] = F(0)
    value = determinant(open_chain)
    equal(value, path_polynomial(n, backward, h), ("Toeplitz control", n))
    if value <= 0:
        raise ArithmeticError("The pinned energy must be above the entire path spectrum.")
    return 4 * (n + 1) + 2


def resolvent_checks(n):
    # Rational inverse images of the spectral parameter, testing both sides of the ellipse.
    pairs = [(F(1, 3), F(3, 4)), (F(2), F(1, 8)), (F(-2), F(-1, 8)),
             (F(4, 3), F(2)), (F(-1, 3), F(1, 2))]
    for u, v in pairs:
        rows = shifted_ring(n, u * v, u + v)
        cofactor = determinant([row[1:] for row in rows[1:]])
        # The manuscript uses (C - lambda I)^(-1).
        entry = -cofactor / determinant(rows)
        expected = (u ** n / (1 - u ** n) - v ** n / (1 - v ** n)) / (u - v)
        equal(entry, expected, ("cyclic Green function", n, u, v))
    return len(pairs)


def one_sided_checks(n):
    # For a signed stride, the cycle containing site zero has length n/gcd(n,stride).
    # Test exact finite Green entries on both sides of the symbol circle and at its center.
    checks = 0
    for stride in (-3, -1, 1, 3):
        length = n // gcd(n, stride)
        for x in (F(0), F(2, 3), F(-5, 2)):
            rows = [[F(0)] * n for _ in range(n)]
            for col in range(n):
                rows[col][col] = x
            for col in range(n):
                rows[(col + stride) % n][col] -= 1
            green = -determinant([row[1:] for row in rows[1:]]) / determinant(rows)
            equal(green, x ** (length - 1) / (1 - x ** length),
                  ("signed one-sided symbol", n, stride, x))
            checks += 1
    return checks


if __name__ == "__main__":
    total = sum(polynomial_checks(n) + resolvent_checks(n) + one_sided_checks(n)
                for n in range(4, 13))
    print(f"PASS: {total} exact rational checks, ring sizes 4 through 12.")
