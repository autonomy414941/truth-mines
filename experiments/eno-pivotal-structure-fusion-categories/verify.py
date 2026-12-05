#!/usr/bin/env python3
"""Certify the associativity parity rank for the AnyonWiki ring FR^{9,0}_{38}."""

from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

LABELS = range(1, 10)
UNIT = 1
TABLE = Path(__file__).with_name("fr38.csv")


def load_table():
    support = set()
    for line in TABLE.read_text().splitlines():
        first, second, third, multiplicity = map(int, line.split(","))
        triple = first, second, third
        if multiplicity != 1 or any(label not in LABELS for label in triple):
            raise ValueError(f"Not a multiplicity-one triple on the nine labels: {line}")
        if triple in support:
            raise ValueError(f"Duplicate fusion triple: {line}")
        support.add(triple)

    for triple in support:
        if any(perm not in support for perm in permutations(triple)):
            raise ValueError(f"Fusion multiplicities are not symmetric: {triple}")
    for first, second in product(LABELS, repeat=2):
        if ((UNIT, first, second) in support) != (first == second):
            raise ValueError(f"Invalid unit or duality at {first}, {second}")

    return {
        (first, second): {third for third in LABELS if (first, second, third) in support}
        for first, second in product(LABELS, repeat=2)
    }


def parity_system(fusion, *, normalize_squares):
    triples = [
        (first, second, third)
        for first, second, third in combinations_with_replacement(LABELS, 3)
        if first != UNIT
        and third in fusion[first, second]
        and (not normalize_squares or first < second < third)
    ]
    bits = {triple: 1 << column for column, triple in enumerate(triples)}

    def pairing(first, second, third, fourth):
        intermediates = fusion[first, second] & fusion[third, fourth]
        mask = 0
        for label in intermediates:
            mask ^= bits.get(tuple(sorted((first, second, label))), 0)
            mask ^= bits.get(tuple(sorted((third, fourth, label))), 0)
        return len(intermediates), mask

    equations = []
    for first, second, third, fourth in combinations_with_replacement(LABELS, 4):
        count, mask = pairing(first, second, third, fourth)
        for size, other_mask in (
            pairing(first, third, second, fourth),
            pairing(first, fourth, second, third),
        ):
            if size != count:
                raise ValueError(f"Wrong unsigned associativity at {first, second, third, fourth}")
            equations.append(mask ^ other_mask)
    return len(triples), equations


def binary_rank(equations):
    pivots = {}
    for row in equations:
        while row:
            leading_bit = row.bit_length()
            if leading_bit in pivots:
                row ^= pivots[leading_bit]
            else:
                pivots[leading_bit] = row
                break
    return len(pivots)


def check_codegree_matrix(fusion):
    groups = (0, 0, 1, 1, 2, 2, 2, 2, 2)
    constant = ((7, 1, 4), (1, 2, 8), (4, 8, 17))
    diagonal = (2, 15, 15)
    for first, second in product(LABELS, repeat=2):
        actual = sum(len(fusion[label, first] & fusion[label, second]) for label in LABELS)
        i = groups[first - 1]
        j = groups[second - 1]
        expected = constant[i][j] + (diagonal[i] if first == second else 0)
        if actual != expected:
            raise ValueError(f"Wrong codegree matrix entry at {first}, {second}")
    print("Codegree matrix checked on all 81 entries.")


def main():
    fusion = load_table()
    columns, equations = parity_system(fusion, normalize_squares=True)
    rank = binary_rank(equations)
    if columns != 18 or rank != columns:
        raise SystemExit(f"Expected rank 18 on 18 sign bits, got {rank} on {columns}.")
    print(f"FR^{{9,0}}_38: {len(equations)} pairing comparisons, rank {rank} on {columns} sign bits.")

    columns, equations = parity_system(fusion, normalize_squares=False)
    rank = binary_rank(equations)
    if (columns, rank) != (47, 38):
        raise SystemExit(f"Expected rank 38 on 47 bits without normalization, got {rank} on {columns}.")
    print(f"Negative control without square normalization: rank {rank} on {columns} sign bits.")
    check_codegree_matrix(fusion)


if __name__ == "__main__":
    main()
