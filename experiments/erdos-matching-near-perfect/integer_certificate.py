"""Certify all five-uniform endpoints by integer polynomial differences."""

from collections import Counter
from itertools import combinations
from math import comb, factorial, prod


def row_coefficients():
    """Count labelled subsets directly. Coefficients have common denominator four."""
    charges = Counter()
    for size in range(1, 5):
        for subset in combinations(range(29), size):
            blocks = {v // 5 for v in subset if v < 25}
            width = len(blocks)
            if not width:
                continue
            residual = sum(v >= 25 for v in subset)
            surplus = size - width
            if residual:
                row = (4 * (residual + 1), 4 * (4 - residual), 0)
            else:
                row = (5 * (4 - surplus), 0, 5 * surplus)
            for i, coefficient in enumerate(row):
                charges[size, width, i] += coefficient
    return charges


def falling(x, count):
    return prod(x - i for i in range(count))


def slacks(s, charges):
    # Scale 1-load by 100000 times the falling factorial (s)_5.
    b = 1 + (s + 1) // 6
    u = s - 4
    loss = [0, 0, 0]
    for (size, width, i), coefficient in charges.items():
        term = comb(b, 5 - size) * factorial(5 - width) * falling(s, width)
        loss[i] += coefficient * term
    factors = (8, 2 * u, u)
    total = 100000 * falling(s, 5)
    return [total - multiplier * subtotal for multiplier, subtotal in zip(factors, loss)]


def verify():
    charges = row_coefficients()
    coefficients = []
    for base in range(138, 144):
        samples = [slacks(base + 6 * x, charges) for x in range(6)]
        for values in zip(*samples):
            while values:
                coefficients.append(values[0])
                values = [b - a for a, b in zip(values, values[1:])]
    assert len(coefficients) == 108
    assert min(coefficients) == 10192320000
    assert slacks(137, charges)[0] < 0
    print(f"{len(coefficients)} positive Newton coefficients, minimum {min(coefficients)}.")


if __name__ == "__main__":
    verify()
