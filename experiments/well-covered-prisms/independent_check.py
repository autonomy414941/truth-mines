#!/usr/bin/env python3
"""Check Theorem C and the certificates in PROOF.md on graph6 input."""

from collections import defaultdict
from itertools import combinations
import sys
from typing import NamedTuple


def read_graph6(line):
    prefix = b">>graph6<<"
    if line.startswith(prefix):
        line = line[len(prefix):]
    if not line or any(byte < 63 or byte > 126 for byte in line):
        raise ValueError("invalid graph6 characters or missing graph")
    values = [byte - 63 for byte in line]
    if values[0] != 63:
        order, start = values[0], 1
    else:
        start = 8 if len(values) > 1 and values[1] == 63 else 4
        if len(values) < start:
            raise ValueError("truncated graph6 order")
        order = 0
        order_start = 2 if start == 8 else 1
        for value in values[order_start:start]:
            order = (order << 6) | value
        if order < (258048 if start == 8 else 63):
            raise ValueError("invalid extended graph6 order")

    edge_count = order * (order - 1) // 2
    if len(values) != start + (edge_count + 5) // 6:
        raise ValueError("incorrect graph6 payload length")
    padding = (-edge_count) % 6
    if padding and values[-1] & ((1 << padding) - 1):
        raise ValueError("nonzero graph6 padding")
    adjacency = [0] * order
    bit = 0
    for right in range(order):
        for left in range(right):
            if values[start + bit // 6] & (1 << (5 - bit % 6)):
                adjacency[left] |= 1 << right
                adjacency[right] |= 1 << left
            bit += 1
    return adjacency


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def open_neighborhood(adjacency, members):
    neighbors = 0
    for vertex in vertices(members):
        neighbors |= adjacency[vertex]
    return neighbors


def is_independent(adjacency, members):
    return all(not adjacency[vertex] & members for vertex in vertices(members))


def independent_sets(adjacency, remaining, selected=0, closed=0):
    """Yield each independent subset of the region and its closed neighborhood."""
    yield selected, closed
    while remaining:
        bit = remaining & -remaining
        remaining ^= bit
        neighbors = adjacency[bit.bit_length() - 1]
        yield from independent_sets(
            adjacency, remaining & ~neighbors, selected | bit, closed | bit | neighbors
        )


def maximal_independent_sets(adjacency, region):
    for members, covered in independent_sets(adjacency, region):
        if region & ~covered == 0:
            yield members


def triangle(adjacency):
    for first, neighbors in enumerate(adjacency):
        for second in vertices(neighbors):
            common = neighbors & adjacency[second]
            if common:
                return first, second, next(vertices(common))
    return None


def prism(adjacency):
    order = len(adjacency)
    layer_one = [neighbors | (1 << (order + v)) for v, neighbors in enumerate(adjacency)]
    layer_two = [(neighbors << order) | (1 << v) for v, neighbors in enumerate(adjacency)]
    return layer_one + layer_two


def is_well_covered(adjacency):
    universe = (1 << len(adjacency)) - 1
    sizes = {members.bit_count() for members in maximal_independent_sets(adjacency, universe)}
    return len(sizes) == 1


def isolating_sets(adjacency):
    universe = (1 << len(adjacency)) - 1
    isolators = defaultdict(list)
    for members, covered in independent_sets(adjacency, universe):
        outside = universe & ~covered
        if outside and outside & (outside - 1) == 0:
            isolators[outside.bit_length() - 1].append(members)
    return isolators


class Certificate(NamedTuple):
    layer_one: int
    layer_two: int
    support: int
    leaf_one: int
    leaf_two: int


def certificate_errors(adjacency, order, certificate):
    first, second, support, leaf_one, leaf_two = certificate
    selected = first | (second << order)
    closed = selected | open_neighborhood(adjacency, selected)
    errors = []
    if not is_independent(adjacency, selected):
        errors.append("S is not independent")
    if leaf_one == leaf_two:
        errors.append("leaves coincide")
    for vertex in (support, leaf_one, leaf_two):
        if closed & (1 << vertex):
            errors.append(f"prism vertex {vertex} is in N[S]")
    for leaf in (leaf_one, leaf_two):
        remaining = adjacency[leaf] & ~closed
        if remaining != 1 << support:
            errors.append(
                f"leaf {leaf} has neighbors {list(vertices(remaining))} outside N[S]"
                f" (expected [{support}])"
            )
    return errors


def vertical_certificates(adjacency, x, near):
    order = len(adjacency)
    universe = (1 << order) - 1
    region = universe & ~((1 << x) | adjacency[x] | near)
    for c in maximal_independent_sets(adjacency, region):
        for y in vertices(adjacency[x]):
            if not adjacency[y] & c:
                yield Certificate(c, near, x, order + x, y)


def twins_certificates(x, isolator, hits):
    for (y, at_y), (z, at_z) in combinations(hits.items(), 2):
        if at_y == at_z:
            yield Certificate(isolator & ~at_y, at_y, x, y, z)


def shared_certificates(adjacency, x, isolator, hits):
    for y, at_y in hits.items():
        if any(z != y and at_z & ~at_y == 0 for z, at_z in hits.items()):
            continue
        rest = isolator & ~at_y
        for a in vertices(at_y):
            d = 0
            for u in vertices(adjacency[a] & ~adjacency[x]):
                if not adjacency[u] & rest:
                    d |= 1 << u
            for other in vertices(adjacency[a] & adjacency[x] & ~(1 << y)):
                yield Certificate(rest, d | (1 << other), y, x, a)


def star_certificates(neighbors, far, near, missing):
    for y, outside in missing.items():
        for first, second in combinations(vertices(outside), 2):
            yield Certificate(far | (neighbors & ~(1 << y)), near, y, first, second)


def path_certificates(adjacency, neighbors, far, hits, missing):
    omitted = {y: outside.bit_length() - 1 for y, outside in missing.items()}
    witnesses = {
        (y, z): hits[y] & adjacency[omitted[z]]
        for y in hits
        for z in hits
    }
    for (w, y), at_w in witnesses.items():
        if not at_w:
            continue
        for z in hits:
            at_y = witnesses[y, z]
            if at_y and not witnesses[w, z]:
                t_w = next(vertices(at_w))
                t_y = next(vertices(at_y))
                yield Certificate(
                    far | (neighbors & ~(1 << y)),
                    (1 << omitted[z]) | (1 << t_w),
                    y,
                    t_y,
                    omitted[y],
                )


class Audit:
    def __init__(self):
        self.graphs = 0
        self.well_covered = 0
        self.pairs = 0
        self.choices = 0
        self.certificates = 0
        self.endings = dict.fromkeys((2, 3, 4, 8, 11), 0)
        self.failures = 0

    def fail(self, context, detail):
        self.failures += 1
        print(f"{context}: {detail}", file=sys.stderr)

    def check_certificate(self, prism_adjacency, order, cert, context):
        errors = certificate_errors(prism_adjacency, order, cert)
        if errors:
            self.fail(context, f"{cert}: {', '.join(errors)}")
        return not errors

    def summary(self):
        endings = " ".join(f"L{lemma}={count}" for lemma, count in self.endings.items())
        return (
            f"graphs={self.graphs} well_covered_prisms={self.well_covered} "
            f"graph_x_pairs={self.pairs} graph_x_Q_choices={self.choices} "
            f"certificates_c={self.certificates} endings_d[{endings}] failures={self.failures}"
        )


def check_choice(audit, adjacency, x, far, family, early, context):
    for lemma in (2, 3, 4):
        for isolator in family:
            for cert in early[isolator][lemma]:
                if lemma != 2 or far & ~cert.layer_one == 0:
                    return lemma, isolator, cert

    universe = (1 << len(adjacency)) - 1
    neighbors = adjacency[x]
    remote = universe & ~((1 << x) | neighbors | far | open_neighborhood(adjacency, far))
    sides = {y: remote & adjacency[y] for y in vertices(neighbors)}
    family_union = 0
    missing_by_set = {}
    failures_before = audit.failures
    for isolator in family:
        family_union |= isolator
        for vertex in vertices(isolator):
            if (adjacency[vertex] & neighbors).bit_count() > 1:
                audit.fail(context, f"Corollary 5 fails at J={isolator:#x}, vertex {vertex}")
        missing = {y: side & ~isolator for y, side in sides.items()}
        missing_by_set[isolator] = missing
        for y, outside in missing.items():
            if not outside:
                audit.fail(context, f"Lemma 7 fails at J={isolator:#x}, y={y}")
    for vertex in vertices(remote):
        if not family_union & (1 << vertex):
            audit.fail(context, f"Lemma 6 fails: no J contains {vertex}")
        if (adjacency[vertex] & neighbors).bit_count() != 1:
            audit.fail(context, f"Lemma 6 fails: vertex {vertex} needs exactly one neighbor in Y")
    if audit.failures != failures_before:
        return None

    for isolator in family:
        cert = next(star_certificates(
            neighbors, far, isolator & ~far, missing_by_set[isolator]
        ), None)
        if cert is not None:
            return 8, isolator, cert

    hits_by_set = {}
    for isolator in family:
        omitted = remote & ~isolator
        omitted_neighbors = open_neighborhood(adjacency, omitted)
        if not is_independent(adjacency, omitted):
            audit.fail(context, f"Lemma 9 fails: B is not independent at J={isolator:#x}")
        swap = far | omitted | (isolator & remote & ~omitted_neighbors)
        if swap not in family:
            audit.fail(context, f"Lemma 9 fails: J* is outside the family at J={isolator:#x}")
        hits = {y: isolator & adjacency[y] for y in sides}
        hits_by_set[isolator] = hits
        for y, at_y in hits.items():
            if not at_y & omitted_neighbors:
                audit.fail(context, f"Lemma 10 fails at J={isolator:#x}, y={y}")
    if audit.failures != failures_before:
        return None

    for isolator in family:
        cert = next(path_certificates(
            adjacency, neighbors, far, hits_by_set[isolator], missing_by_set[isolator]
        ), None)
        if cert is not None:
            return 11, isolator, cert

    audit.fail(context, "no excluded configuration found")
    return None


def check_graph(audit, adjacency, graph6):
    order = len(adjacency)
    prism_adjacency = prism(adjacency)
    well_covered = is_well_covered(prism_adjacency)
    audit.well_covered += well_covered
    isolators = isolating_sets(adjacency)
    nonisolated = [x for x in isolators if adjacency[x]]
    if well_covered != (not nonisolated):
        audit.fail(graph6, f"Theorem C fails (well-covered={well_covered}, x={nonisolated})")

    for x in nonisolated:
        audit.pairs += 1
        neighbors = adjacency[x]
        near_region = open_neighborhood(adjacency, neighbors)
        by_far = defaultdict(list)
        early = {}
        for isolator in isolators[x]:
            near = isolator & near_region
            by_far[isolator & ~near].append(isolator)
            hits = {y: isolator & adjacency[y] for y in vertices(neighbors)}
            early[isolator] = {
                2: list(vertical_certificates(adjacency, x, near)),
                3: list(twins_certificates(x, isolator, hits)),
                4: list(shared_certificates(adjacency, x, isolator, hits)),
            }
            for lemma, certificates in early[isolator].items():
                for cert in certificates:
                    audit.certificates += 1
                    context = f"{graph6} (c) L{lemma}, x={x}, J={isolator:#x}"
                    audit.check_certificate(prism_adjacency, order, cert, context)

        for far, family in by_far.items():
            if any(far != other and far & ~other == 0 for other in by_far):
                continue
            audit.choices += 1
            context = f"{graph6} (d), x={x}, Q={far:#x}"
            result = check_choice(audit, adjacency, x, far, family, early, context)
            if result is not None:
                lemma, isolator, cert = result
                if audit.check_certificate(
                    prism_adjacency, order, cert, f"{context}, L{lemma}, J={isolator:#x}"
                ):
                    audit.endings[lemma] += 1


def main():
    audit = Audit()
    for line_number, raw in enumerate(sys.stdin.buffer, 1):
        line = raw.strip()
        if not line or line == b">>graph6<<":
            continue
        try:
            adjacency = read_graph6(line)
        except ValueError as error:
            audit.fail(f"line {line_number}", str(error))
            break
        audit.graphs += 1
        graph6 = line.decode("ascii")
        triple = triangle(adjacency)
        if triple is not None:
            audit.fail(f"line {line_number} ({graph6})", f"triangle on {triple}")
            break
        check_graph(audit, adjacency, graph6)
    print(audit.summary())
    return int(audit.failures != 0)


if __name__ == "__main__":
    sys.exit(main())
