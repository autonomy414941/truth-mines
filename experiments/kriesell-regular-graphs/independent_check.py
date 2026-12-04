#!/usr/bin/env python3
"""Check the stated regular-graph results by exhaustive vertex-set search."""

import argparse
from collections import Counter
from itertools import combinations, product
import sys


SUMMARY_FIELDS = (
    "graphs", "skipped", "not_one_tough", "checked", "without_small_set",
    "atoms", "atom_edges_covered", "critical_edges",
    "critical_edges_inside_atoms", "failures",
)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask
    yield 0


def adjacency_from_edges(order, edges):
    adjacency = [0] * order
    for x, y in edges:
        adjacency[x] |= 1 << y
        adjacency[y] |= 1 << x
    return adjacency


def decode_graph6(line):
    values = [ord(char) - 63 for char in line]
    if not values or any(value < 0 or value > 63 for value in values):
        raise ValueError("expected graph6 characters in the range '?' to '~'")
    order = values[0]
    if order == 63:
        raise ValueError("extended graph6 orders are unsupported")
    bit_count = order * (order - 1) // 2
    if len(values) != 1 + (bit_count + 5) // 6:
        raise ValueError("graph6 length does not match the vertex count")
    padding = -bit_count % 6
    if padding and values[-1] & ((1 << padding) - 1):
        raise ValueError("graph6 padding bits must be zero")

    # graph6 stores the upper triangle by columns, most significant bit first.
    edges = []
    position = 0
    for y in range(order):
        for x in range(y):
            if values[1 + position // 6] & (1 << (5 - position % 6)):
                edges.append((x, y))
            position += 1
    return adjacency_from_edges(order, edges)


def component_count(adjacency, remaining):
    count = 0
    while remaining:
        count += 1
        frontier = remaining & -remaining
        remaining ^= frontier
        while frontier and remaining:
            bit = frontier & -frontier
            frontier ^= bit
            new_vertices = adjacency[bit.bit_length() - 1] & remaining
            remaining ^= new_vertices
            frontier |= new_vertices
    return count


def toughness_violations(adjacency, full, removable):
    for removed in subsets(removable):
        count = component_count(adjacency, full ^ removed)
        if count >= 2 and count > removed.bit_count():
            yield removed, count


def check_graph(name, adjacency):
    counts = Counter(graphs=1)

    def fail(statement, detail):
        print(f"FAIL {statement} graph={name!r} {detail}")
        counts["failures"] += 1

    degrees = {neighbors.bit_count() for neighbors in adjacency}
    if len(degrees) != 1 or min(degrees) < 3:
        counts["skipped"] += 1
        return counts
    degree = degrees.pop()
    full = (1 << len(adjacency)) - 1
    if next(toughness_violations(adjacency, full, full), None) is not None:
        counts["skipped"] += 1
        counts["not_one_tough"] += 1
        return counts
    counts["checked"] += 1

    edges = [
        (x, y) for y, neighbors in enumerate(adjacency)
        for x in vertices(neighbors & ((1 << y) - 1))
    ]
    critical = {}
    for x, y in edges:
        without_edge = adjacency.copy()
        without_edge[x] ^= 1 << y
        without_edge[y] ^= 1 << x
        # Removing either endpoint makes the edge deletion irrelevant.
        removable = full ^ ((1 << x) | (1 << y))
        witnesses = list(toughness_violations(without_edge, full, removable))
        if witnesses:
            critical[x, y] = witnesses
    counts["critical_edges"] = len(critical)

    small_sets = {}
    for mask in range(1, full):
        outside = full ^ mask
        boundary = sum((adjacency[v] & outside).bit_count() for v in vertices(mask))
        if boundary < degree:
            small_sets[mask] = boundary
    atoms = [
        mask for mask in small_sets
        if all(part not in small_sets for part in subsets(mask) if part != mask)
    ]
    counts["atoms"] = len(atoms)

    if not small_sets:
        counts["without_small_set"] += 1
        for edge in critical:
            fail("Theorem B", f"critical edge={edge}")

    has_atom_with_connected_complement = False
    critical_inside_atoms = set()
    for atom in atoms:
        outside = full ^ atom
        complement_count = component_count(adjacency, outside)
        has_atom_with_connected_complement |= complement_count == 1
        boundary = small_sets[atom]
        atom_vertices = tuple(vertices(atom))
        attachments = 0
        for v in atom_vertices:
            exterior_neighbors = (adjacency[v] & outside).bit_count()
            if exterior_neighbors:
                attachments |= 1 << v
            if 2 * exterior_neighbors > boundary:
                fail("Lemma E", f"atom={atom_vertices} vertex={v} "
                     f"outside_neighbors={exterior_neighbors} boundary={boundary}")
        attachment_count = attachments.bit_count()
        if attachment_count < 2 or (boundary == 3 and attachment_count != 3):
            fail("Lemma E", f"atom={atom_vertices} attachments={attachment_count} "
                 f"boundary={boundary}")

        for edge in edges:
            x, y = edge
            ends = (1 << x) | (1 << y)
            if ends & atom != ends:
                continue
            if complement_count == 1 and (attachments & ~ends).bit_count() <= 1:
                counts["atom_edges_covered"] += 1
                if edge in critical:
                    fail("Theorem A", f"atom={atom_vertices} critical edge={edge}")
            if edge in critical:
                critical_inside_atoms.add(edge)
                for removed, components in critical[edge]:
                    removed_attachments = (removed & attachments).bit_count()
                    if removed_attachments >= 2:
                        continue
                    if (removed & atom == removed and removed_attachments == 0
                            and complement_count >= 2 and boundary >= degree - 2):
                        continue
                    fail("Proposition C", f"atom={atom_vertices} edge={edge} "
                         f"S={tuple(vertices(removed))} components={components}")

    if small_sets and not has_atom_with_connected_complement:
        fail("Lemma D", "no atom has a connected complement")
    counts["critical_edges_inside_atoms"] = len(critical_inside_atoms)

    if len(critical) == len(edges):
        if not any(2 < boundary < degree for boundary in small_sets.values()):
            fail("Theorem 1", "every edge is critical")
        if degree == 3:
            fail("Corollary 2", "every edge is critical")
        if degree == 4:
            fail("Corollary 3", "every edge is critical")
    return counts


def summary(counts):
    return " ".join(f"{field}={counts[field]}" for field in SUMMARY_FIELDS)


def self_test():
    k4 = adjacency_from_edges(4, combinations(range(4), 2))
    k33 = adjacency_from_edges(6, product(range(3), range(3, 6)))
    diamond_edges = [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    double_diamond = adjacency_from_edges(
        8, diamond_edges + [(x + 4, y + 4) for x, y in diamond_edges] + [(0, 4), (1, 5)]
    )
    # The two diamonds are atoms. Each covers four edges under Theorem A.
    # The joining edges and the edge between the two centers of each diamond are critical.
    cases = (
        ("K4", k4, Counter(graphs=1, checked=1, without_small_set=1)),
        ("K3,3", k33, Counter(graphs=1, checked=1, without_small_set=1)),
        ("two joined diamonds", double_diamond,
         Counter(graphs=1, checked=1, atoms=2, atom_edges_covered=8,
                 critical_edges=4, critical_edges_inside_atoms=2)),
    )
    total = Counter()
    for name, adjacency, expected in cases:
        actual = check_graph(name, adjacency)
        if summary(actual) != summary(expected):
            print(f"FAIL self-test graph={name!r} expected [{summary(expected)}] "
                  f"got [{summary(actual)}]")
            actual["failures"] += 1
        total.update(actual)
    return total


def check_input(lines):
    total = Counter()
    for line_number, raw_line in enumerate(lines, start=1):
        line = raw_line.strip().removeprefix(">>graph6<<")
        if not line:
            continue
        try:
            adjacency = decode_graph6(line)
        except ValueError as error:
            print(f"FAIL graph6 graph={line!r} line={line_number} {error}")
            total["failures"] += 1
            continue
        total.update(check_graph(line, adjacency))
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="check three built-in graphs")
    args = parser.parse_args()
    counts = self_test() if args.self_test else check_input(sys.stdin)
    print(summary(counts))
    return int(counts["failures"] != 0)


if __name__ == "__main__":
    sys.exit(main())
