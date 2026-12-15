"""List required chord sets for the triangle and quadrilateral cases."""

import argparse
import csv
import sys
from itertools import combinations, permutations

from verify_exchanges import FixedCycle


def short_cycle_supports(fixed, length):
    for vertices in combinations(fixed.vertices, length):
        for tail in permutations(vertices[1:]):
            if tail[0] < tail[-1]:
                yield fixed.support((vertices[0],) + tail)


def canonical_support(fixed, clause):
    edges = [fixed.chords[-literal] for literal in clause]
    images = []
    for sign in (1, -1):
        for shift in fixed.vertices:
            literals = []
            for a, b in edges:
                u = (sign * a + shift) % fixed.order
                v = (sign * b + shift) % fixed.order
                literals.append(-fixed.ids[min(u, v), max(u, v)])
            images.append(tuple(sorted(literals)))
    return min(images)


def anchor_cases(order):
    fixed = FixedCycle(order)
    triangles = set(short_cycle_supports(fixed, 3))
    for length in (3, 4):
        supports = triangles if length == 3 else set(short_cycle_supports(fixed, length))
        for support in sorted({canonical_support(fixed, clause) for clause in supports}):
            if any(
                fixed.is_exchange(part)
                for size in range(2, len(support) + 1)
                for part in combinations(support, size)
            ):
                continue
            if length == 4 and any(
                part in triangles
                for size in range(1, min(3, len(support)) + 1)
                for part in combinations(support, size)
            ):
                continue
            yield length, tuple(-literal for literal in reversed(support))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=range(5, 23))
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("cycle_length", "required_chord_ids"))
    for length, chords in anchor_cases(args.order):
        writer.writerow((length, " ".join(map(str, chords))))


if __name__ == "__main__":
    main()
