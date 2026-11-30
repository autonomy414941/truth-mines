#!/usr/bin/env python3
"""Reproduce the smaller witness using exact corank coefficients of forests."""

import argparse
from functools import cache
from itertools import combinations, product, zip_longest
from math import prod


# AFTD OP-1239, Definition 2. Keep its vertex numbers to make deletions explicit.
AFTD_EDGES = (
    (0, 1), (0, 3), (0, 8), (1, 2), (1, 4), (2, 6), (2, 7),
    (3, 5), (3, 21), (4, 12), (4, 16), (5, 13), (5, 14),
    (6, 9), (6, 18), (7, 10), (7, 15), (8, 11), (8, 26),
    (10, 19), (10, 30), (11, 27), (11, 33), (12, 22),
    (13, 17), (14, 24), (16, 20), (16, 31), (18, 29),
    (18, 32), (20, 23), (20, 28), (23, 25), (28, 34), (29, 35),
)
DELETED = (26, 27, 33)
ATTACHMENT_LEAVES = (19, 30, 32)


def vertex_indices(vertices):
    while vertices:
        bit = vertices & -vertices
        yield bit.bit_length() - 1
        vertices ^= bit


def polynomial_sum(left, right, multiplier=1):
    return tuple(a + multiplier * b for a, b in zip_longest(left, right, fillvalue=0))


def forest_coefficients(adjacency):
    @cache
    def coefficients(vertices):
        if not vertices:
            return (1,)
        for vertex in vertex_indices(vertices):
            neighbors = adjacency[vertex] & vertices
            if neighbors.bit_count() <= 1:
                remainder = vertices ^ (1 << vertex)
                without_leaf = coefficients(remainder)
                if not neighbors:
                    return polynomial_sum(without_leaf, (0, *without_leaf))
                return polynomial_sum(without_leaf, coefficients(remainder ^ neighbors), 2)
        raise ValueError("the graph has a cyclic component")

    return coefficients


def check_subcubic_tree(adjacency, vertices):
    pending = vertices & -vertices
    seen = 0
    degree_sum = 0
    while pending:
        vertex_bit = pending & -pending
        neighbors = adjacency[vertex_bit.bit_length() - 1] & vertices
        degree = neighbors.bit_count()
        if degree > 3:
            raise ValueError("a vertex has degree above three")
        degree_sum += degree
        seen |= vertex_bit
        pending = (pending ^ vertex_bit) | (neighbors & ~seen)
    if seen != vertices or degree_sum != 2 * (vertices.bit_count() - 1):
        raise ValueError("the graph is not a tree")


def corank_triple(coefficients, k):
    return (coefficients + (0, 0, 0))[k - 1:k + 2]


def check_path_extensions(adjacency, witness, coefficients):
    for leaf in ATTACHMENT_LEAVES:
        present = witness & (1 << leaf)
        if not present or (adjacency[leaf] & witness).bit_count() != 1:
            raise ValueError("each attachment vertex must be a leaf")

    polynomials = {}
    for count in range(len(ATTACHMENT_LEAVES) + 1):
        for removed in combinations(ATTACHMENT_LEAVES, count):
            remaining = witness ^ sum(1 << v for v in removed)
            polynomial = coefficients(remaining)
            triple = corank_triple(polynomial, 7)
            if len(polynomial) > 9 or (removed and triple[2] != 0):
                raise ValueError("corank 8 must be the fixed highest nonzero coefficient")
            polynomials[removed] = polynomial
            print(f"deleted={removed} coranks 6, 7, 8: {triple}")

    if corank_triple(polynomials[()], 7) != (1844736, 15104, 128):
        raise ValueError("the witness coefficients differ from the Lean certificate")

    # The deficit is concave in each normalized path weight separately.
    # Its minimum on the cube occurs at one of these corners.
    for corner in product((0, 2), repeat=len(ATTACHMENT_LEAVES)):
        weights = dict(zip(ATTACHMENT_LEAVES, corner))
        total = ()
        for removed, polynomial in polynomials.items():
            total = polynomial_sum(total, polynomial, prod(weights[v] for v in removed))
        left, middle, right = corank_triple(total, 7)
        deficit = left * right - middle * middle
        if deficit <= 0:
            raise ValueError(f"no failure of log-concavity at corner {corner}")
        # Each adjacent difference is affine in each path weight separately.
        if total[0] >= total[1] or any(a <= b for a, b in zip(total[1:], total[2:])):
            raise ValueError(f"no strict mode at corank 1 at corner {corner}")
        print(f"weights={corner} deficit={deficit} strict_mode_corank=1")


def pruning_search(adjacency, vertices, coefficients, depth):
    level = {vertices}
    for step in range(depth + 1):
        failures = []
        for tree in level:
            counts = coefficients(tree)
            if any(b * b < a * c for a, b, c in zip(counts, counts[1:], counts[2:])):
                failures.append(tuple(vertex_indices(vertices ^ tree)))
        print(f"removed={step} tested={len(level)} witnesses={sorted(failures)}")
        if step < depth:
            level = {
                tree ^ (1 << vertex)
                for tree in level
                for vertex in vertex_indices(tree)
                if (adjacency[vertex] & tree).bit_count() == 1
            }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prune", action="store_true", help="search all deletions of up to three leaves")
    args = parser.parse_args()

    adjacency = [0] * 36
    for u, v in AFTD_EDGES:
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    coefficients = forest_coefficients(adjacency)
    original = (1 << len(adjacency)) - 1
    witness = original ^ sum(1 << v for v in DELETED)
    check_subcubic_tree(adjacency, original)
    check_subcubic_tree(adjacency, witness)
    published = corank_triple(coefficients(original), 8)
    if published != (4666944, 32640, 256):
        raise ValueError("failed to reproduce the AFTD coefficients")

    print(f"AFTD coranks 7, 8, 9: {published}")
    print(f"Witness order: {witness.bit_count()}")
    check_path_extensions(adjacency, witness, coefficients)
    if args.prune:
        pruning_search(adjacency, original, coefficients, depth=len(DELETED))


if __name__ == "__main__":
    main()
