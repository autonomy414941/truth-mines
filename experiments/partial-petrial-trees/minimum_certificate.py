"""Recheck the exhaustive counts and the one-path family from order 31."""

import argparse
from ast import literal_eval
import csv
from pathlib import Path
import re

from certificate import check_subcubic_tree, forest_coefficients, polynomial_sum, vertex_indices
from verify_enumeration import decode_tree, unrooted_shape


# OEIS A000672, starting at order 1.
SUBCUBIC_COUNTS = (
    1, 1, 1, 2, 2, 4, 6, 11, 18, 37, 66, 135, 265, 552, 1132, 2410,
    5098, 11020, 23846, 52233, 114796, 254371, 565734, 1265579, 2841632,
    6408674, 14502229, 32935002, 75021750, 171404424, 392658842, 901842517,
)
BRANCH = "((())(()((())(()))))"
TERMINAL_LEAF = 8  # Depth-first vertex index in the order-31 witness encoding.


def check_aftd_candidate(source, adjacency):
    definition = re.search(r":=\s*simple_graph_of_edge_list\s*(\[.*?\])", source.read_text(), re.S)
    if definition is None:
        raise ValueError("could not find the AFTD edge list")
    published_edges = literal_eval(definition[1])
    witness_edges = {
        (u, v)
        for u, neighbors in enumerate(adjacency)
        for v in vertex_indices(neighbors)
        if u < v
    }
    if len(published_edges) != len(witness_edges) or set(published_edges) != witness_edges:
        raise ValueError("the AFTD edge list differs from the order-31 witness")
    print(f"AFTD candidate matches all {len(witness_edges)} edges")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--aftd-candidate", type=Path, help="compare with the pinned AFTD Lean file")
    args = parser.parse_args()
    with Path(__file__).with_name("enumeration.csv").open(newline="") as source:
        rows = list(csv.DictReader(source))
    if [int(row["order"]) for row in rows] != list(range(1, 33)):
        raise ValueError("the enumeration must include every order from 1 through 32")
    if tuple(int(row["trees"]) for row in rows) != SUBCUBIC_COUNTS:
        raise ValueError("enumeration counts differ from OEIS A000672")
    if [int(row["non_log_concave"]) for row in rows] != [0] * 30 + [1, 1]:
        raise ValueError("unexpected counts of failures of log-concavity")

    shape = "(" + BRANCH * 3 + ")"
    if rows[30]["witness"] != shape:
        raise ValueError("the order-31 witness does not have the expected shape")
    adjacency = decode_tree(shape)
    vertices = (1 << len(adjacency)) - 1
    check_subcubic_tree(adjacency, vertices)
    if args.aftd_candidate is not None:
        check_aftd_candidate(args.aftd_candidate, adjacency)
    if adjacency[TERMINAL_LEAF].bit_count() != 1:
        raise ValueError("the attachment vertex must be a leaf")
    coefficients = forest_coefficients(adjacency)
    full = coefficients(vertices)
    deleted = coefficients(vertices ^ (1 << TERMINAL_LEAF))
    if full[5:] != (1274976, 8416, 64) or deleted[5:] != (742144, 7136, 64):
        raise ValueError("the coefficients differ from the Lean certificate")
    if full[5] * deleted[7] + deleted[5] * full[7] - 2 * full[6] * deleted[6] != 8982528:
        raise ValueError("unexpected linear coefficient of the normalized deficit")
    if deleted[5] * deleted[7] > deleted[6] ** 2:
        raise ValueError("the normalized deficit must be concave")

    extended = [*adjacency, 1 << TERMINAL_LEAF]
    extended[TERMINAL_LEAF] |= 1 << len(adjacency)
    if unrooted_shape(extended) != unrooted_shape(decode_tree(rows[31]["witness"])):
        raise ValueError("the order-32 witness is not the one-vertex extension")

    print(f"order=31 corank_coefficients={full}")
    for weight in (0, 2):
        total = polynomial_sum(full, deleted, weight)
        deficit = total[5] * total[7] - total[6] ** 2
        if deficit <= 0:
            raise ValueError(f"no failure of log-concavity at weight {weight}")
        if total[0] >= total[1] or any(a <= b for a, b in zip(total[1:], total[2:])):
            raise ValueError(f"no strict mode at corank 1 at weight {weight}")
        print(f"weight={weight} deficit={deficit} strict_mode_corank=1")


if __name__ == "__main__":
    main()
