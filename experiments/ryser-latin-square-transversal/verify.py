"""Cross-check signed margins by congruence closure and integer elimination."""

import argparse
from collections import Counter
from itertools import permutations, product


def reduced_squares(n):
    symbols = tuple(range(n))
    rows = [symbols]
    used = [{i} for i in symbols]

    def extend():
        row = len(rows)
        if row == n:
            yield tuple(rows)
            return
        for tail in permutations(i for i in symbols if i != row):
            candidate = (row, *tail)
            if any(value in column for column, value in zip(used, candidate)):
                continue
            rows.append(candidate)
            for column, value in zip(used, candidate):
                column.add(value)
            yield from extend()
            for column, value in zip(used, candidate):
                column.remove(value)
            rows.pop()

    yield from extend()


def abelian_quotient(square):
    n = len(square)
    indices = range(n)
    labels = list(indices)

    def merge(i, j):
        source, target = sorted((labels[i], labels[j]), reverse=True)
        if source != target:
            labels[:] = [target if x == source else x for x in labels]

    for i, j in product(indices, repeat=2):
        merge(square[i][j], square[j][i])
    for i, j, k in product(indices, repeat=3):
        merge(square[square[i][j]][k], square[i][square[j][k]])
    while True:
        previous = labels.copy()
        for i, j in product(indices, repeat=2):
            merge(square[i][j], square[labels[i]][labels[j]])
        if labels == previous:
            return labels


def incidence_basis(square):
    """Eliminate integer columns by Euclidean operations preserving their span."""
    n = len(square)
    basis = {}
    for i, j in product(range(n), repeat=2):
        column = [0] * (3 * n)
        column[i] = column[n + j] = column[2 * n + square[i][j]] = 1
        for index in range(3 * n):
            if index not in basis:
                if column[index]:
                    basis[index] = column if column[index] > 0 else [-x for x in column]
                    break
                continue
            pivot = basis[index]
            while column[index]:
                quotient = column[index] // pivot[index]
                column = [a - quotient * b for a, b in zip(column, pivot)]
                if column[index]:
                    column, pivot = pivot, column
            basis[index] = pivot
    return sorted(basis.items())


def attainable(basis, margins):
    remaining = list(margins)
    for index, pivot in basis:
        quotient, remainder = divmod(remaining[index], pivot[index])
        if remainder:
            return False
        remaining = [a - quotient * b for a, b in zip(remaining, pivot)]
    return not any(remaining)


def near_margins(n, i, j, k):
    margins = [1] * (3 * n)
    margins[i] = margins[n + j] = margins[2 * n + k] = 0
    return margins


def check_square(square):
    n = len(square)
    basis = incidence_basis(square)
    labels = abelian_quotient(square)
    fibers = Counter(labels)
    q, remainder = divmod(n, len(fibers))
    if remainder or set(fibers.values()) != {q}:
        raise ValueError("nonuniform abelian quotient")
    group_sum = 0
    for label in labels:
        group_sum = labels[square[group_sum][label]]
    if attainable(basis, [1] * (3 * n)) != (group_sum == 0):
        raise ValueError("incorrect constant unit margin")
    if not attainable(basis, [2] * (3 * n)):
        raise ValueError("missing constant margin two")
    for i, j in product(range(n), repeat=2):
        count = 0
        for k in range(n):
            expected = labels[square[i][j]] == labels[square[group_sum][k]]
            observed = attainable(basis, near_margins(n, i, j, k))
            if expected != observed:
                raise ValueError(f"margin mismatch at holes {(i, j, k)} in {square}")
            count += observed
        if count != q:
            raise ValueError("wrong number of possible missing symbols")
    return len(fibers), group_sum != 0


def group_table(rotations, signs, base):
    elements = list(product(range(signs), range(rotations)))
    return tuple(
        tuple(
            ((a + b) % signs) * rotations + (x + base**a * y) % rotations
            for b, y in elements
        )
        for a, x in elements
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wrong-hole", action="store_true", help="test an infeasible claim")
    args = parser.parse_args()
    cyclic_six = group_table(6, 1, 1)
    if args.wrong_hole:
        basis = incidence_basis(cyclic_six)
        if not attainable(basis, near_margins(6, 0, 0, 2)):
            parser.exit(1, "Rejected the claimed holes (0, 0, 2) in the cyclic square of order 6\n")
        parser.exit(0, "Incorrectly accepted the displaced hole\n")

    for n, expected_count in enumerate((1, 1, 1, 4, 56), start=1):
        count = 0
        for square in reduced_squares(n):
            check_square(square)
            count += 1
        if count != expected_count:
            raise ValueError(f"enumerated {count} squares at order {n}, expected {expected_count}")
    fixtures = (
        (cyclic_six, (6, True)),
        (group_table(8, 1, 1), (8, True)),
        (group_table(4, 2, 1), (8, False)),
        (group_table(3, 2, -1), (2, True)),
        (group_table(4, 2, -1), (4, False)),
    )
    for square, expected in fixtures:
        if check_square(square) != expected:
            raise ValueError("wrong quotient size or uniform-margin obstruction")
    print("Verified all hole triples in 63 reduced squares and 5 larger group tables.")


if __name__ == "__main__":
    main()
