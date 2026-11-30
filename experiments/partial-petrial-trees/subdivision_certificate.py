#!/usr/bin/env python3
"""Check subdivision certificates for subcubic trees with few branch vertices."""

import argparse
from functools import cache

from certificate import forest_coefficients, vertex_indices
from verify_enumeration import extend_by_one_leaf, unrooted_shape


def skeleton_edges(branch_tree):
    edges = []
    leaf = len(branch_tree)
    for vertex, neighbors in enumerate(branch_tree):
        edges.extend((vertex, child) for child in vertex_indices(neighbors) if vertex < child)
        for _ in range(3 - neighbors.bit_count()):
            edges.append((vertex, leaf))
            leaf += 1
    return edges


def corner_polynomial(edges, mask):
    adjacency = [0] * (len(edges) + 1)

    def join(a, b):
        adjacency[a] |= 1 << b
        adjacency[b] |= 1 << a

    for index, (a, b) in enumerate(edges):
        if mask & (1 << index):
            new_vertex = len(adjacency)
            adjacency.append(0)
            join(a, new_vertex)
            a = new_vertex
        join(a, b)
    return forest_coefficients(adjacency)((1 << len(adjacency)) - 1)


def submasks(mask):
    subset = mask
    while True:
        yield subset
        if not subset:
            return
        subset = (subset - 1) & mask


# The rows select p^2 at r=0, q^2 at r=1, and the three coefficients
# after substituting (p, q) = (2s+2t, s+3t) for r >= 2.
SUBDIVISION_WEIGHTS = ((1, 0, 0), (0, 0, 1), (4, 2, 1), (8, 8, 6), (4, 6, 9))


def monomial_margins(coefficients, common, different):
    indices = range(1, len(coefficients[0]) - 1)
    if not different:
        a = coefficients[common]
        return tuple(a[k] * a[k] - a[k - 1] * a[k + 1] for k in indices)

    # Place the lowest differing edge in B and sum both pair orders.
    totals = [0] * len(indices)
    for side in submasks(different & (different - 1)):
        a = coefficients[common | side]
        b = coefficients[common | (different ^ side)]
        for k in indices:
            totals[k - 1] += 2 * a[k] * b[k] - a[k - 1] * b[k + 1] - b[k - 1] * a[k + 1]
    return tuple(totals)


def split_margins(margins, bit):
    @cache
    def split(common, different):
        p_squared = margins(common, different)
        mixed = margins(common, different | bit)
        q_squared = margins(common | bit, different)
        return tuple(
            tuple(a * p + b * m + c * q for p, m, q in zip(p_squared, mixed, q_squared))
            for a, b, c in SUBDIVISION_WEIGHTS
        )

    return split


def certify(margins, free_edges, negative):
    if not negative:
        return True
    if not free_edges:
        return False

    # A new negative coefficient must come from a line with a negative entry.
    best = None
    for edge in range(free_edges.bit_length()):
        bit = 1 << edge
        if not free_edges & bit:
            continue
        lines = {(common & ~bit, different & ~bit) for common, different in negative}
        split = split_margins(margins, bit)
        remaining = [set() for _ in SUBDIVISION_WEIGHTS]
        for line in lines:
            for pending, values in zip(remaining, split(*line)):
                if min(values) < 0:
                    pending.add(line)
        count = sum(map(len, remaining))
        if count == 0:
            return True
        if best is None or count < best[0]:
            best = count, bit, split, remaining

    _, bit, split, remaining = best
    for part, pending in enumerate(remaining):
        def restricted(common, different, part=part):
            return split(common, different)[part]

        if not certify(restricted, free_edges ^ bit, pending):
            return False
    return True


def check_skeleton(edges):
    size = 1 << len(edges)
    full_mask = size - 1
    coefficients = [corner_polynomial(edges, mask) for mask in range(size)]
    width = max(map(len, coefficients))
    coefficients = [row + (0,) * (width - len(row)) for row in coefficients]

    def margins(common, different):
        return monomial_margins(coefficients, common, different)

    negative = set()
    for common in range(size):
        for different in submasks(full_mask ^ common):
            if min(margins(common, different)) < 0:
                negative.add((common, different))
    return certify(cache(margins), full_mask, negative)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-branches", type=int, choices=range(1, 7), default=6)
    args = parser.parse_args()
    trees = [(0,)]
    for count in range(1, args.max_branches + 1):
        for tree in trees:
            if not check_skeleton(skeleton_edges(tree)):
                parser.exit(1, f"Subdivision certificate failed for {unrooted_shape(tree)}\n")
        print(f"{count} degree-three vertices: certified {len(trees)} trees", flush=True)
        if count < args.max_branches:
            trees = extend_by_one_leaf(trees)


if __name__ == "__main__":
    main()
