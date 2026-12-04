#!/usr/bin/env python3
"""Check the graph statements in statements.md on graph6 input."""

import argparse
from collections import Counter
from itertools import combinations, product
import sys


GRAPH6_HEADER = ">>graph6<<"
SUMMARY_FIELDS = (
    "graphs", "skipped", "not_one_tough", "checked", "without_small_set",
    "atoms", "atom_edges_covered", "critical_edges", "critical_edges_inside_atoms",
    "atoms_with_atom_complement", "failures",
)


def graph_from_edges(order, edges):
    neighbors = [0] * order
    for x, y in edges:
        neighbors[x] |= 1 << y
        neighbors[y] |= 1 << x
    return tuple(neighbors)


def decode_graph6(line):
    values = [ord(char) - 63 for char in line.removeprefix(GRAPH6_HEADER)]
    if not values or any(value < 0 or value > 63 for value in values):
        raise ValueError("invalid graph6 characters or empty record")

    if values[0] < 63:
        order, start = values[0], 1
    else:
        long_count = len(values) >= 2 and values[1] == 63
        count_start, start = (2, 8) if long_count else (1, 4)
        if len(values) < start:
            raise ValueError("incomplete graph6 vertex count")
        order = 0
        for value in values[count_start:start]:
            order = (order << 6) | value
        if order < (258048 if long_count else 63):
            raise ValueError("noncanonical graph6 vertex count")

    bit_count = order * (order - 1) // 2
    if len(values) - start != (bit_count + 5) // 6:
        raise ValueError("incorrect graph6 edge data length")
    padding = -bit_count % 6
    if padding and values[-1] & ((1 << padding) - 1):
        raise ValueError("nonzero graph6 padding")

    edges = []
    position = 0
    for y in range(order):
        for x in range(y):
            value = values[start + position // 6]
            if value & (1 << (5 - position % 6)):
                edges.append((x, y))
            position += 1
    return graph_from_edges(order, edges)


def vertices_in(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def reachable(neighbors, allowed, start):
    """Return the component containing start, a single vertex bit."""
    reached = pending = start
    while pending:
        bit = pending & -pending
        pending ^= bit
        new_vertices = neighbors[bit.bit_length() - 1] & allowed & ~reached
        reached |= new_vertices
        pending |= new_vertices
    return reached


def components(neighbors, remaining):
    while remaining:
        component = reachable(neighbors, remaining, remaining & -remaining)
        yield component
        remaining ^= component


def component_counts(neighbors, whole):
    """Index component counts by the set of vertices kept."""
    counts = [0] * (whole + 1)
    for kept in range(1, whole + 1):
        first = reachable(neighbors, kept, kept & -kept)
        counts[kept] = 1 + counts[kept ^ first]
    return counts


def violates_toughness(component_count, removed_count):
    return component_count >= 2 and component_count > removed_count


def without_edge(neighbors, edge):
    x, y = edge
    reduced = list(neighbors)
    reduced[x] ^= 1 << y
    reduced[y] ^= 1 << x
    return reduced


def critical_witnesses(neighbors, whole, counts, edges):
    """For each critical edge, retain all sets witnessing failed 1-toughness."""
    # Deleting a surviving edge can add only one component. It does so exactly
    # when its endpoints are disconnected after the deletion.
    candidate_cuts = [
        removed for removed in range(whole + 1)
        if violates_toughness(counts[whole ^ removed] + 1, removed.bit_count())
    ]
    witnesses = {}
    for edge, ends in edges.items():
        x, y = edge
        reduced = without_edge(neighbors, edge)
        cuts = [
            removed for removed in candidate_cuts
            if not (ends & removed)
            and not (reachable(reduced, whole ^ removed, 1 << x) & (1 << y))
        ]
        if cuts:
            witnesses[edge] = cuts
    return witnesses


def boundary_sizes(neighbors, whole, degree):
    sizes = [0] * (whole + 1)
    for subset in range(1, whole + 1):
        bit = subset & -subset
        rest = subset ^ bit
        inside_neighbors = (neighbors[bit.bit_length() - 1] & rest).bit_count()
        sizes[subset] = sizes[rest] + degree - 2 * inside_neighbors
    return sizes


def find_atoms(small_sets):
    # Every proper subset has a smaller mask. If it is small, it is or
    # contains an atom already found in this pass.
    atoms = []
    for subset in small_sets:
        if not any(subset & atom == atom for atom in atoms):
            atoms.append(subset)
    return set(atoms)


def local_witness_exists(reduced, atom, ends, attachments):
    allowed = atom & ~ends
    # A witness contains at least two attachments, so it is nonempty.
    removed = allowed
    while removed:
        attached_count = (removed & attachments).bit_count()
        if attached_count >= 2:
            count = sum(1 for _ in components(reduced, atom ^ removed))
            if count >= removed.bit_count() + 2 - attached_count:
                return True
        removed = (removed - 1) & allowed
    return False


def check_graph(name, neighbors):
    stats = Counter(graphs=1)

    def fail(statement, detail):
        print(f"FAIL {statement} graph={name!r} {detail}")
        stats["failures"] += 1

    degrees = {adjacent.bit_count() for adjacent in neighbors}
    if len(degrees) != 1 or min(degrees) < 3:
        stats["skipped"] = 1
        return stats
    degree = degrees.pop()
    whole = (1 << len(neighbors)) - 1
    counts = component_counts(neighbors, whole)
    cuts = boundary_sizes(neighbors, whole, degree)
    small_sets = [subset for subset in range(1, whole) if cuts[subset] < degree]

    if any(violates_toughness(counts[whole ^ removed], removed.bit_count())
           for removed in range(whole + 1)):
        stats["not_one_tough"] = 1
        if not small_sets:
            fail("Theorem B", "the graph has no small set and fails 1-toughness")
        return stats

    stats["checked"] = 1
    edges = {
        (x, y): (1 << x) | (1 << y)
        for x, adjacent in enumerate(neighbors)
        for y in vertices_in(adjacent) if x < y
    }
    witnesses = critical_witnesses(neighbors, whole, counts, edges)
    reduced_graphs = {edge: without_edge(neighbors, edge) for edge in witnesses}
    stats["critical_edges"] = len(witnesses)
    minimally_tough = len(witnesses) == len(edges)

    atoms = find_atoms(small_sets)
    stats["atoms"] = len(atoms)
    if not small_sets:
        stats["without_small_set"] = 1
        for edge in witnesses:
            fail("Theorem B", f"edge={edge} is critical")
    elif not any(counts[whole ^ atom] == 1 for atom in atoms):
        fail("Lemma D", "no atom has a connected complement")

    if minimally_tough:
        if not any(2 < cuts[subset] < degree for subset in small_sets):
            fail("Theorem 1", "every edge is critical")
        if degree == 3:
            fail("Corollary 2", "every edge is critical")
        if degree == 4:
            fail("Corollary 3", "every edge is critical")
        if degree <= 4:
            fail("Corollary 4", f"degree={degree} and every edge is critical")
        if degree < 5 or not atoms:
            fail("Corollary 5", f"degree={degree} atoms={len(atoms)}")

    critical_inside_atoms = set()
    for atom in sorted(atoms):
        outside = whole ^ atom
        boundary = cuts[atom]
        atom_label = f"atom={list(vertices_in(atom))}"
        complement_is_atom = outside in atoms
        if complement_is_atom:
            stats["atoms_with_atom_complement"] += 1

        attachments = 0
        for vertex in vertices_in(atom):
            outside_degree = (neighbors[vertex] & outside).bit_count()
            if outside_degree:
                attachments |= 1 << vertex
            if 2 * outside_degree > boundary:
                fail("Lemma E", f"{atom_label} vertex={vertex} outside_degree={outside_degree}")
        attachment_count = attachments.bit_count()
        if attachment_count < 2 or (boundary == 3 and attachment_count != 3):
            fail("Lemma E", f"{atom_label} boundary={boundary} attachments={attachment_count}")

        if minimally_tough and (
            boundary < 3 or complement_is_atom or attachment_count < 3
            or (degree == 6 and boundary != 4)
        ):
            fail("Corollary 5", f"{atom_label} boundary={boundary} attachments={attachment_count}"
                 f" complement_is_atom={complement_is_atom}")

        for edge, ends in edges.items():
            if ends & atom != ends:
                continue
            detail = f"{atom_label} edge={edge}"
            other_attachments = (attachments & ~ends).bit_count()
            if other_attachments <= 1:
                stats["atom_edges_covered"] += 1
                if edge in witnesses:
                    fail("Theorem A", detail)
            if minimally_tough and (
                other_attachments < 2 or (attachment_count == 3 and ends & attachments == ends)
            ):
                fail("Corollary 5", detail)
            if edge not in witnesses:
                continue

            critical_inside_atoms.add(edge)
            if complement_is_atom and boundary >= 3:
                fail("Proposition F", detail)

            reduced = reduced_graphs[edge]
            for removed in witnesses[edge]:
                removed_attachments = (removed & attachments).bit_count()
                first_alternative = False
                if removed_attachments >= 2:
                    t = sum((neighbors[v] & outside).bit_count()
                            for v in vertices_in(removed & atom))
                    outside_components = [
                        part for part in components(reduced, whole ^ removed)
                        if part & atom == 0
                    ]
                    deficit = sum(degree - cuts[part] for part in outside_components)
                    lower_bound = degree - boundary + t - 2
                    has_other_atom = any(
                        cuts[part] < degree
                        and any(other != atom and other & part == other for other in atoms)
                        for part in outside_components
                    )
                    first_alternative = deficit >= lower_bound > 0 and has_other_atom
                second_alternative = (
                    removed & outside == 0 and removed_attachments == 0
                    and counts[outside] >= 2 and attachment_count >= 4
                    and boundary >= degree - 2
                )
                if not (first_alternative or second_alternative):
                    fail("Proposition C", f"{detail} S={list(vertices_in(removed))}")

            if counts[outside] == 1 or attachment_count <= 3:
                if not local_witness_exists(reduced, atom, ends, attachments):
                    fail("Corollary 6", f"{detail} has no local witness")

    stats["critical_edges_inside_atoms"] = len(critical_inside_atoms)
    return stats


def print_summary(stats):
    print(" ".join(f"{field}={stats[field]}" for field in SUMMARY_FIELDS))


def self_test():
    diamond = [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    joined_diamonds = diamond + [(x + 4, y + 4) for x, y in diamond] + [(0, 4), (1, 5)]
    # K4 and K3,3 have no small sets. The joined diamonds have two
    # complementary atoms and four critical edges (the joins and the centers).
    cases = [
        ("K4", graph_from_edges(4, combinations(range(4), 2)), dict(without_small_set=1)),
        ("K3,3", graph_from_edges(6, product(range(3), range(3, 6))), dict(without_small_set=1)),
        ("joined diamonds", graph_from_edges(8, joined_diamonds),
         dict(atoms=2, atom_edges_covered=8, critical_edges=4,
              critical_edges_inside_atoms=2, atoms_with_atom_complement=2)),
    ]
    totals = Counter()
    for name, neighbors, expected_fields in cases:
        stats = check_graph(name, neighbors)
        expected = Counter(graphs=1, checked=1, **expected_fields)
        for field in SUMMARY_FIELDS:
            if stats[field] != expected[field]:
                print(f"FAIL self-test graph={name!r} {field}={stats[field]} "
                      f"expected={expected[field]}")
                totals["failures"] += 1
        totals.update(stats)
    print_summary(totals)
    return int(totals["failures"] > 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="check three built-in graphs")
    if parser.parse_args().self_test:
        return self_test()

    totals = Counter()
    for line_number, line in enumerate(sys.stdin, start=1):
        record = line.strip()
        if not record or record == GRAPH6_HEADER:
            continue
        try:
            neighbors = decode_graph6(record)
        except ValueError as error:
            print(f"FAIL graph6 input graph={record!r} line={line_number} {error}")
            totals["failures"] += 1
            continue
        totals.update(check_graph(record, neighbors))
    print_summary(totals)
    return int(totals["failures"] > 0)


if __name__ == "__main__":
    sys.exit(main())
