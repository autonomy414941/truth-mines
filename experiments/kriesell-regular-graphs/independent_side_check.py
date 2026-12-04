#!/usr/bin/env python3
import argparse
from itertools import combinations, product
import sys


NEGATIVE_INFINITY = float("-inf")


def decode_graph6(graph):
    header = ">>graph6<<"
    if graph.startswith(header):
        graph = graph[len(header):]
    if not graph or not 0 <= ord(graph[0]) - 63 <= 12:
        raise ValueError("expected a graph6 graph on at most 12 vertices")
    n = ord(graph[0]) - 63
    data = [ord(char) - 63 for char in graph[1:]]
    bit_count = n * (n - 1) // 2
    if len(data) != (bit_count + 5) // 6 or any(not 0 <= x < 64 for x in data):
        raise ValueError("invalid graph6 data")
    pairs = ((x, y) for y in range(n) for x in range(y))
    edges = tuple(sorted(
        (x, y) for i, (x, y) in enumerate(pairs)
        if data[i // 6] & (1 << (5 - i % 6))
    ))
    return n, edges


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def components(adjacency, remaining):
    while remaining:
        pending = remaining & -remaining
        remaining ^= pending
        component = pending
        while pending:
            bit = pending & -pending
            pending ^= bit
            newly_reached = adjacency[bit.bit_length() - 1] & remaining
            pending |= newly_reached
            component |= newly_reached
            remaining ^= newly_reached
        yield component


def patterns(port_count):
    # Blocks are ordered by their first port. An omitted port is deleted.
    if port_count == 0:
        yield ()
        return
    port = 1 << (port_count - 1)
    for blocks in patterns(port_count - 1):
        yield blocks
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block | port,) + blocks[i + 1:]
        yield blocks + (port,)


def join(left, right):
    count = len(left) + len(right)
    parents = list(range(count))

    def root(block):
        while parents[block] != block:
            block = parents[block]
        return block

    for i, a in enumerate(left):
        for j, b in enumerate(right, start=len(left)):
            if a & b:
                first, second = root(i), root(j)
                if first != second:
                    parents[first] = second
                    count -= 1
    return count


def pattern_values(adjacency, port_masks, endpoints=0):
    all_vertices = len(port_masks) - 1
    values = {}
    nonempty_values = {}
    for removed in range(all_vertices + 1):
        if removed & endpoints:
            continue
        parts = tuple(components(adjacency, all_vertices ^ removed))
        if endpoints and any(part & endpoints == endpoints for part in parts):
            continue
        blocks = [port_masks[part] for part in parts if port_masks[part]]
        pattern = tuple(sorted(blocks, key=lambda block: block & -block))
        value = len(parts) - len(blocks) - bin(removed).count("1")
        values[pattern] = max(values.get(pattern, NEGATIVE_INFINITY), value)
        if removed and not endpoints:
            nonempty_values[pattern] = max(
                nonempty_values.get(pattern, NEGATIVE_INFINITY), value
            )
    return values, nonempty_values


def maximum_scores(values, all_patterns, join_rows):
    # For a fixed pattern of Z, join is constant, so only the largest val matters.
    scores = [NEGATIVE_INFINITY] * len(all_patterns)
    for pattern, value in values.items():
        if pattern not in join_rows:
            join_rows[pattern] = tuple(join(pattern, k) for k in all_patterns)
        for i, joined in enumerate(join_rows[pattern]):
            score = value + joined
            if score > scores[i]:
                scores[i] = score
    return scores


def side_test(r, n, edges):
    adjacency = [0] * n
    for x, y in edges:
        adjacency[x] |= 1 << y
        adjacency[y] |= 1 << x
    deficits = [r - bin(neighbors).count("1") for neighbors in adjacency]
    k = sum(deficits)
    if min(deficits, default=0) < 0 or not 0 < k < r:
        return None

    all_vertices = (1 << n) - 1
    for subset in range(1, all_vertices):
        outside = all_vertices ^ subset
        boundary = sum(
            bin(adjacency[v] & outside).count("1") + deficits[v]
            for v in vertices(subset)
        )
        if boundary < r:
            return None

    vertex_ports = []
    next_port = 0
    for deficit in deficits:
        vertex_ports.append(((1 << deficit) - 1) << next_port)
        next_port += deficit
    port_masks = [0] * (all_vertices + 1)
    for subset in range(1, all_vertices + 1):
        bit = subset & -subset
        port_masks[subset] = port_masks[subset ^ bit] | vertex_ports[bit.bit_length() - 1]

    all_patterns = tuple(patterns(k))
    full = (1 << k) - 1
    join_rows = {}
    values, nonempty_values = pattern_values(adjacency, port_masks)
    original_scores = maximum_scores(values, all_patterns, join_rows)
    nonempty_scores = maximum_scores(nonempty_values, all_patterns, join_rows)
    second_clause = [
        sum(pattern) == full and score <= 0
        for pattern, score in zip(all_patterns, nonempty_scores)
    ]

    passing = []
    for x, y in edges:
        edge_removed = adjacency.copy()
        edge_removed[x] ^= 1 << y
        edge_removed[y] ^= 1 << x
        values, _ = pattern_values(edge_removed, port_masks, (1 << x) | (1 << y))
        separated_scores = maximum_scores(values, all_patterns, join_rows)
        if any(
            separated > original or (eligible and separated >= 1)
            for separated, original, eligible in zip(
                separated_scores, original_scores, second_clause
            )
        ):
            passing.append((x, y))
    return k, tuple(passing)


def reference_components(nodes, edges):
    groups = [{node} for node in nodes]
    for x, y in edges:
        first = next(group for group in groups if x in group)
        second = next(group for group in groups if y in group)
        if first is not second:
            first.update(second)
            groups.remove(second)
    return groups


def reference_side_test(r, n, edges):
    nodes = set(range(n))
    degrees = [sum(v in edge for edge in edges) for v in range(n)]
    owners = [v for v, degree in enumerate(degrees) for _ in range(r - degree)]
    k = len(owners)
    if any(degree > r for degree in degrees) or not 0 < k < r:
        return None
    subsets = [set(z) for size in range(n + 1) for z in combinations(range(n), size)]
    for subset in subsets[1:-1]:
        cut = sum((x in subset) != (y in subset) for x, y in edges)
        if cut + sum(v in subset for v in owners) < r:
            return None

    # Independently assign labels to ports, with label zero denoting deletion.
    all_patterns = set()
    for labels in product(range(k + 1), repeat=k):
        all_patterns.add(frozenset(
            frozenset(port for port, label in enumerate(labels) if label == block)
            for block in set(labels) - {0}
        ))

    def configurations(deleted_edge=None):
        rows = []
        for z in subsets:
            if deleted_edge and z.intersection(deleted_edge):
                continue
            components_left = reference_components(nodes - z, (
                (x, y) for x, y in edges if (x, y) != deleted_edge and x not in z and y not in z
            ))
            if deleted_edge and any(set(deleted_edge) <= part for part in components_left):
                continue
            blocks = [
                {port for port, owner in enumerate(owners) if owner in part}
                for part in components_left
            ]
            rows.append((z, [block for block in blocks if block], blocks.count(set()) - len(z)))
        return rows

    def score(row, pattern):
        _, left, value = row
        right = list(pattern)
        links = ((i, j) for i, first in enumerate(left)
                 for j, second in enumerate(right, start=len(left)) if first & second)
        return value + len(reference_components(range(len(left) + len(right)), links))

    original = configurations()
    baseline = {pattern: [score(row, pattern) for row in original] for pattern in all_patterns}
    passing = []
    for edge in edges:
        separated = configurations(edge)
        passes = False
        for pattern, scores in baseline.items():
            best = max((score(row, pattern) for row in separated), default=NEGATIVE_INFINITY)
            if best > max(scores) or (
                sum(map(len, pattern)) == k and best >= 1
                and all(value <= 0 for (z, _, _), value in zip(original, scores) if z)
            ):
                passes = True
        if passes:
            passing.append(edge)
    return k, tuple(passing)


def self_test():
    cases = [
        (5, 6, {(0, 1), (0, 2)}),
        (5, 6, {(0, 1), (2, 3)}),
        (3, 4, {(0, 1)}),
        (3, 4, set()),
        (2, 4, set()),
    ]
    for r, n, missing in cases:
        edges = tuple(edge for edge in combinations(range(n), 2) if edge not in missing)
        actual = side_test(r, n, edges)
        expected = reference_side_test(r, n, edges)
        if actual != expected:
            print(f"self-test failed for R={r}, n={n}, missing={sorted(missing)}: "
                  f"got {actual}, expected {expected}", file=sys.stderr)
            return 1
    print("self-test ok")
    return 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("R", type=int, nargs="?")
    parser.add_argument("mode", choices=("list",), nargs="?")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    if args.R is None:
        parser.error("R is required")

    sides = atoms = all_edges_pass = edges_total = passing_total = 0
    for line in sys.stdin:
        sides += 1
        graph = line.strip()
        n, edges = decode_graph6(graph)
        result = side_test(args.R, n, edges)
        if result is None:
            continue
        k, passing = result
        atoms += 1
        m, p = len(edges), len(passing)
        edges_total += m
        passing_total += p
        all_edges_pass += m == p
        if args.mode == "list":
            suffix = "".join(f" {x}-{y}" for x, y in passing)
            print(f"{graph} ports={k} edges={m} passing={p}{suffix}")
        elif m == p:
            print(f"PASS {graph}")
    print(f"sides={sides} atoms={atoms} all_edges_pass={all_edges_pass} "
          f"edges={edges_total} edges_passing={passing_total}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
