#!/usr/bin/env python3
"""Verify the uniform connected spanning subgraph counterexample."""

import argparse
from fractions import Fraction
from math import prod

U = (0, 1, 2)
W = (3, 4, 5)
X, Y = 6, 7
FULL = (1 << 8) - 1

MARKED = ((0, 1), (X, Y))
GROUPS = (
    tuple((u, w) for u in U for w in W),
    ((X, 2),),
    ((X, 0), (X, 1)),
    tuple((Y, w) for w in W),
)
WITNESS = (18, 73, 1159, 385)
EXPECTED = (
    6356143433252732035,
    79579629743671193251,
    1260518047740465275685,
    15781827553883805791685,
)


def path_edges(lengths):
    return [(u, v, length) for group, length in zip(GROUPS, lengths) for u, v in group]


def connected(edges):
    blocks = [1 << v for v in range(8)]
    for u, v in edges:
        first, second = blocks[u], blocks[v]
        if first != second:
            joined = first | second
            for w in range(8):
                if joined & (1 << w):
                    blocks[w] = joined
    return blocks[0] == FULL


def by_edge_subsets(background):
    counts = []
    for flag in range(4):
        marked = [edge for i, edge in enumerate(MARKED) if flag & (1 << i)]
        count = 0
        for bits in range(1 << len(background)):
            if bits.bit_count() + len(marked) < 7:
                continue
            included = marked.copy()
            multiplicity = 1
            for i, (u, v, length) in enumerate(background):
                if bits & (1 << i):
                    included.append((u, v))
                else:
                    multiplicity *= length
            if connected(included):
                count += multiplicity
        counts.append(count)
    return tuple(counts)


def by_root_component(background):
    edges = [((1 << u) | (1 << v), length) for u, v, length in background]
    marks = [(1 << u) | (1 << v) for u, v in MARKED]
    total = [prod(length + 1 for edge, length in edges if edge & s == edge)
             for s in range(FULL + 1)]
    counts = []
    for flag in range(4):
        forced = [edge for i, edge in enumerate(marks) if flag & (1 << i)]
        count = [0] * (FULL + 1)
        for s in range(1, FULL + 1):
            root = s & -s
            count[s] = total[s]
            other = (s - 1) & s
            while other:
                if other & root == 0:
                    component = s ^ other
                    if all(not (edge & component and edge & other) for edge in forced):
                        missing = prod(length for edge, length in edges
                                       if edge & component and edge & other)
                        count[s] -= count[component] * total[other] * missing
                other = (other - 1) & s
        counts.append(count[FULL])
    return tuple(counts)


def covariance(counts):
    n00, n10, n01, n11 = counts
    return Fraction(n00 * n11 - n10 * n01, sum(counts) ** 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--witness",
        type=int,
        nargs=4,
        default=WITNESS,
        metavar=("UW", "XU3", "XU12", "YW"),
        help="path lengths for the four core edge groups",
    )
    args = parser.parse_args()
    lengths = tuple(args.witness)
    if any(length <= 0 for length in lengths):
        raise SystemExit(f"Path lengths must be positive, got {lengths}")
    background = path_edges(lengths)
    counts = by_edge_subsets(background)
    if counts != by_root_component(background):
        raise SystemExit(f"Counting methods disagree: {counts}")
    if lengths == WITNESS and counts != EXPECTED:
        raise SystemExit(f"Sector counts disagree with expected witness: {counts}")
    cov = covariance(counts)
    if cov <= 0:
        raise SystemExit(f"Expected positive covariance, got {cov}")
    edge_count = len(MARKED) + sum(length for _, _, length in background)
    order = 8 + sum(length - 1 for _, _, length in background)
    print(f"Vertices: {order}. Edges: {edge_count}.")
    print(f"Counts (neither, only e, only f, both): {counts}")
    print(f"Covariance: {cov} (approximately {float(cov):.8g})")


if __name__ == "__main__":
    main()
