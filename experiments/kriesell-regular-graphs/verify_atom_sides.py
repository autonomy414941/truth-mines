#!/usr/bin/env python3
"""Side test for atoms of regular 1-tough graphs (Proposition G of README.md).

Usage:
  verify_atom_sides.py sides R [list]   graph6 sides on stdin
  verify_atom_sides.py graphs           graph6 regular graphs on stdin
  verify_atom_sides.py cuts [PORTS]     graph6 graphs on stdin, regular or not

`sides` reads every graph as a side for the degree R and decides for each edge of an atom
side whether it passes the side test. It prints "PASS <graph6>" for every atom side all of
whose edges pass, or with `list` one line for every atom side with its passing edges, and
then a summary line.

`graphs` checks Proposition G on whole graphs. For every regular 1-tough graph of degree at
least 3 it finds the atoms and the critical edges by brute force, and reports a failure if a
critical edge inside an atom does not pass the side test in the graph induced by the atom.

`cuts` checks the argument of Proposition G without regularity and without atoms. For every
1-tough graph and every nonempty proper vertex set A with at most PORTS (default 4) edges
leaving it, the ports are these edges, and every critical edge inside A must pass the side
test in the graph induced by A.
"""

from __future__ import annotations

import functools
import sys

import verify_atom_theorem as va

Pattern = tuple[int, ...]
MINUS_INFINITY = -10 ** 6


def all_patterns(k: int) -> list[Pattern]:
    """All patterns on k ports: 0 = deleted, blocks numbered from 1 by first appearance."""
    result: list[Pattern] = []

    def extend(prefix: list[int], blocks: int) -> None:
        if len(prefix) == k:
            result.append(tuple(prefix))
            return
        for label in range(blocks + 2):
            extend(prefix + [label], max(blocks, label))

    extend([], 0)
    return result


def pattern_and_value(comps: list[int], subset: int, ports: list[int]) -> tuple[Pattern, int]:
    """Pattern and value of a vertex set, given the components of the graph without it."""
    labels = []
    block_of_component: dict[int, int] = {}
    for port in ports:
        if (subset >> port) & 1:
            labels.append(0)
            continue
        index = next(i for i, comp in enumerate(comps) if (comp >> port) & 1)
        if index not in block_of_component:
            block_of_component[index] = len(block_of_component) + 1
        labels.append(block_of_component[index])
    without_port = len(comps) - len(block_of_component)
    return tuple(labels), without_port - va.popcount(subset)


@functools.lru_cache(maxsize=None)
def join(first: Pattern, second: Pattern) -> int:
    """Number of components of the graph on the blocks of both patterns."""
    parent: dict[tuple[int, int], tuple[int, int]] = {}

    def find(node: tuple[int, int]) -> tuple[int, int]:
        while parent[node] != node:
            node = parent[node]
        return node

    for side, pattern in enumerate((first, second)):
        for label in pattern:
            if label:
                parent[(side, label)] = (side, label)
    for label_first, label_second in zip(first, second):
        if label_first and label_second:
            parent[find((0, label_first))] = find((1, label_second))
    return len({find(node) for node in parent})


def best_values(n: int, adj: list[int], ports: list[int],
                separate: tuple[int, int] | None = None) -> dict[Pattern, int]:
    """Largest value for every pattern, over all vertex sets, the empty set included.

    With `separate = (x, y)`, only sets that contain neither x nor y and leave them in
    different components are used."""
    full = (1 << n) - 1
    best: dict[Pattern, int] = {}
    for subset in range(full + 1):
        if separate is not None:
            x, y = separate
            if (subset >> x) & 1 or (subset >> y) & 1:
                continue
        comps = va.components(adj, full & ~subset)
        if separate is not None:
            comp_x = next(comp for comp in comps if (comp >> x) & 1)
            if (comp_x >> y) & 1:
                continue
        pattern, value = pattern_and_value(comps, subset, ports)
        if value > best.get(pattern, MINUS_INFINITY):
            best[pattern] = value
    return best


def top(values: dict[Pattern, int], pattern: Pattern) -> int:
    """Maximum of value + join over the patterns found, minus infinity if there are none."""
    return max((value + join(found, pattern) for found, value in values.items()),
               default=MINUS_INFINITY)


def passing_edges(n: int, adj: list[int], ports: list[int],
                  edges: list[tuple[int, int]] | None = None) -> dict[tuple[int, int], bool]:
    """Which of the edges (default: all) pass the side test, for ports at the given vertices."""
    patterns = all_patterns(len(ports))
    full = (1 << n) - 1
    best = best_values(n, adj, ports)
    bound = {pattern: top(best, pattern) for pattern in patterns}       # F(K)
    nonempty: dict[Pattern, int] = {}
    for subset in range(1, full + 1):
        pattern, value = pattern_and_value(va.components(adj, full & ~subset), subset, ports)
        if value > nonempty.get(pattern, MINUS_INFINITY):
            nonempty[pattern] = value
    allowed = [pattern for pattern in patterns if 0 not in pattern and top(nonempty, pattern) <= 0]
    results = {}
    for x, y in (va.edges_of(n, adj) if edges is None else edges):
        best_xy = best_values(n, va.delete_edge(adj, x, y), ports, separate=(x, y))
        results[(x, y)] = (any(top(best_xy, pattern) > bound[pattern] for pattern in patterns)
                           or any(top(best_xy, pattern) >= 1 for pattern in allowed))
    return results


def ports_of(n: int, adj: list[int], degree: int) -> list[int] | None:
    """The vertex of every port, or None if a vertex has degree above `degree`."""
    ports = []
    for v in range(n):
        missing = degree - va.popcount(adj[v])
        if missing < 0:
            return None
        ports.extend([v] * missing)
    return ports


def is_atom_side(n: int, adj: list[int], degree: int, ports: list[int]) -> bool:
    if not 0 < len(ports) < degree:
        return False
    full = (1 << n) - 1
    for subset in range(1, full):
        at_subset = sum(1 for port in ports if (subset >> port) & 1)
        if va.boundary(adj, subset) + at_subset < degree:
            return False
    return True


def side_test(n: int, adj: list[int], degree: int) -> dict[tuple[int, int], bool] | None:
    """For an atom side, which edges pass the side test. None if it is not an atom side."""
    ports = ports_of(n, adj, degree)
    if ports is None or not is_atom_side(n, adj, degree, ports):
        return None
    return passing_edges(n, adj, ports)


def run_sides(degree: int, list_edges: bool) -> int:
    sides = atoms = all_pass = edges = edges_passing = 0
    for line in sys.stdin:
        text = line.strip()
        if not text:
            continue
        n, adj = va.parse_graph6(text)
        sides += 1
        results = side_test(n, adj, degree)
        if results is None:
            continue
        atoms += 1
        passing = sorted(edge for edge, ok in results.items() if ok)
        edges += len(results)
        edges_passing += len(passing)
        if len(passing) == len(results):
            all_pass += 1
        if list_edges:
            ports = ports_of(n, adj, degree)
            print(f"{text} ports={len(ports)} edges={len(results)} passing={len(passing)}"
                  + "".join(f" {x}-{y}" for x, y in passing))
        elif len(passing) == len(results):
            print(f"PASS {text}")
    print(f"sides={sides} atoms={atoms} all_edges_pass={all_pass} edges={edges} "
          f"edges_passing={edges_passing}")
    return 0


def induced(adj: list[int], vertices: list[int]) -> list[int]:
    index = {v: i for i, v in enumerate(vertices)}
    sub = [0] * len(vertices)
    for v in vertices:
        for w in vertices:
            if (adj[v] >> w) & 1:
                sub[index[v]] |= 1 << index[w]
    return sub


def run_graphs() -> int:
    graphs = checked = atoms = inside = critical_inside = passing = failures = 0
    for line in sys.stdin:
        text = line.strip()
        if not text:
            continue
        n, adj = va.parse_graph6(text)
        graphs += 1
        degrees = {va.popcount(mask) for mask in adj}
        if len(degrees) != 1 or min(degrees) < 3 or not va.is_one_tough(n, adj):
            continue
        degree = degrees.pop()
        checked += 1
        critical = set(va.critical_edges(n, adj))
        found, _ = va.atoms_of(n, adj, degree)
        for atom in found:
            vertices = [v for v in range(n) if (atom.vertices >> v) & 1]
            results = side_test(len(vertices), induced(adj, vertices), degree)
            if results is None:
                print(f"FAIL the atom {vertices} is not an atom side: {text}")
                failures += 1
                continue
            atoms += 1
            for (a, b), ok in results.items():
                inside += 1
                passing += ok
                edge = (min(vertices[a], vertices[b]), max(vertices[a], vertices[b]))
                if edge in critical:
                    critical_inside += 1
                    if not ok:
                        print(f"FAIL the critical edge {edge} does not pass the side test: {text}")
                        failures += 1
    print(f"graphs={graphs} checked={checked} atoms={atoms} inside_edges={inside} "
          f"critical_edges_inside_atoms={critical_inside} edges_passing={passing} "
          f"failures={failures}")
    return 1 if failures else 0


def run_cuts(max_ports: int) -> int:
    graphs = checked = cuts = critical_inside = failures = 0
    for line in sys.stdin:
        text = line.strip()
        if not text:
            continue
        n, adj = va.parse_graph6(text)
        graphs += 1
        if n < 3 or not va.is_one_tough(n, adj):
            continue
        checked += 1
        critical = va.critical_edges(n, adj)
        full = (1 << n) - 1
        for subset in range(1, full):
            vertices = [v for v in range(n) if (subset >> v) & 1]
            index = {v: i for i, v in enumerate(vertices)}
            inside = [(index[x], index[y]) for x, y in critical if x in index and y in index]
            ports = [index[v] for v in vertices for _ in range(va.popcount(adj[v] & ~subset))]
            if not inside or len(ports) > max_ports:
                continue
            cuts += 1
            for (a, b), ok in passing_edges(len(vertices), induced(adj, vertices), ports, inside).items():
                critical_inside += 1
                if not ok:
                    print(f"FAIL the critical edge {(vertices[a], vertices[b])} does not pass "
                          f"the side test in {vertices}: {text}")
                    failures += 1
    print(f"graphs={graphs} checked={checked} cuts={cuts} "
          f"critical_edges_inside_cuts={critical_inside} failures={failures}")
    return 1 if failures else 0


def main(argv: list[str]) -> int:
    if len(argv) in (3, 4) and argv[1] == "sides" and argv[2].isdigit():
        if len(argv) == 3 or argv[3] == "list":
            return run_sides(int(argv[2]), len(argv) == 4)
    if len(argv) == 2 and argv[1] == "graphs":
        return run_graphs()
    if len(argv) in (2, 3) and argv[1] == "cuts" and (len(argv) == 2 or argv[2].isdigit()):
        return run_cuts(int(argv[2]) if len(argv) == 3 else 4)
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
