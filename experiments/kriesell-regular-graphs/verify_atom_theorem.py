#!/usr/bin/env python3
"""Check the atom theorem of README.md on small regular graphs, following the proof.

Graphs are read in graph6 format from stdin, one per line. For every regular 1-tough graph of
degree at least 3 the program finds the critical edges and the atoms by brute force and checks

* Theorem B: a graph without small sets has no critical edge;
* Theorem A: an edge xy inside an atom that leaves at most one other attachment vertex aside
  is not critical;
* Proposition C and Corollary 6: for every critical edge inside an atom and every vertex set S
  such that (G - xy) - S has at least two components and more than |S|, one of the two
  alternatives holds, with the inequality of the first one and the local test;
* Proposition F: if an atom with at least three boundary edges has an atom as complement, no
  edge inside it is critical;
* Lemma D: a graph with a small set has an atom with connected complement;
* Lemma E: no vertex of an atom has more than d(A) / 2 neighbours outside it;
* with --steps: Steps 0 to 4 and the final count of the proof of Theorem A, for every atom,
  every edge inside it and every vertex set that avoids the ends of the edge.

Vertex sets are bit masks. This is a second implementation next to check_atom_theorem.cpp. It
finds the critical edges directly from the definition (it tests whether G - e is 1-tough), where
the C++ program uses tight sets and bridges. It is meant for graphs on at most about 14 vertices.
"""

from __future__ import annotations

import argparse
import sys
from dataclasses import dataclass, field


class VerificationFailure(Exception):
    """A statement of README.md failed on a graph."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationFailure(message)


def parse_graph6(text: str) -> tuple[int, list[int]]:
    """Order and adjacency masks of a graph6 string on at most 62 vertices."""
    data = [ord(ch) - 63 for ch in text.strip()]
    require(bool(data) and 0 <= data[0] <= 62, "graph6 line with unsupported order")
    n = data[0]
    adj = [0] * n
    bit_index = 0
    for j in range(1, n):
        for i in range(j):
            word = data[1 + bit_index // 6]
            if (word >> (5 - bit_index % 6)) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            bit_index += 1
    return n, adj


def components(adj: list[int], region: int) -> list[int]:
    """Vertex sets of the components of the subgraph induced on the mask `region`."""
    result = []
    while region:
        seen = region & -region
        frontier = seen
        while frontier:
            v = frontier.bit_length() - 1
            frontier &= ~(1 << v)
            new = adj[v] & region & ~seen
            seen |= new
            frontier |= new
        result.append(seen)
        region &= ~seen
    return result


def boundary(adj: list[int], subset: int) -> int:
    """Number of edges with exactly one end in `subset`."""
    total = 0
    rest = subset
    while rest:
        v = rest.bit_length() - 1
        rest &= ~(1 << v)
        total += bin(adj[v] & ~subset).count("1")
    return total


def popcount(mask: int) -> int:
    return bin(mask).count("1")


def edges_of(n: int, adj: list[int]) -> list[tuple[int, int]]:
    return [(i, j) for i in range(n) for j in range(i + 1, n) if (adj[i] >> j) & 1]


def delete_edge(adj: list[int], x: int, y: int) -> list[int]:
    result = list(adj)
    result[x] &= ~(1 << y)
    result[y] &= ~(1 << x)
    return result


def is_one_tough(n: int, adj: list[int]) -> bool:
    """c(G - S) <= |S| for every S with c(G - S) >= 2, by brute force."""
    full = (1 << n) - 1
    for subset in range(full + 1):
        count = len(components(adj, full & ~subset))
        if count >= 2 and count > popcount(subset):
            return False
    return True


def critical_edges(n: int, adj: list[int]) -> list[tuple[int, int]]:
    """Edges e of a 1-tough graph such that G - e is not 1-tough, from the definition."""
    return [(x, y) for x, y in edges_of(n, adj) if not is_one_tough(n, delete_edge(adj, x, y))]


@dataclass
class Atom:
    vertices: int
    boundary_edges: int
    attachment: int
    complement_connected: bool
    complement_is_atom: bool = False


def atoms_of(n: int, adj: list[int], degree: int) -> tuple[list[Atom], int]:
    """Atoms of a regular graph, and the number of its small sets."""
    full = (1 << n) - 1
    small = [x for x in range(1, full) if boundary(adj, x) < degree]
    small.sort(key=popcount)
    atoms: list[Atom] = []
    for candidate in small:
        if any(atom.vertices & candidate == atom.vertices for atom in atoms):
            continue
        attachment = 0
        for v in range(n):
            if (candidate >> v) & 1 and adj[v] & ~candidate:
                attachment |= 1 << v
        atoms.append(Atom(candidate, boundary(adj, candidate), attachment,
                          len(components(adj, full & ~candidate)) == 1))
    sets = {atom.vertices for atom in atoms}
    for atom in atoms:
        atom.complement_is_atom = (full & ~atom.vertices) in sets
    return atoms, len(small)


def check_witnesses(n: int, adj: list[int], degree: int, atom: Atom, x: int, y: int) -> int:
    """Proposition C and Corollary 6 for the critical edge xy inside the atom.

    Returns the number of vertex sets S such that (G - xy) - S has at least two components and
    more than |S|."""
    full = (1 << n) - 1
    reduced = delete_edge(adj, x, y)
    ends = (1 << x) | (1 << y)
    outside = full & ~atom.vertices
    witnesses = 0
    for subset in range(full + 1):
        comps = components(reduced, full & ~subset)
        if len(comps) < 2 or len(comps) <= popcount(subset):
            continue
        witnesses += 1
        where = f"edge {x}-{y}, S={subset:b}, atom={atom.vertices:b}"
        require(subset & ends == 0, f"a witness contains an end of the edge: {where}")
        in_atom = subset & atom.vertices
        in_attachment = popcount(subset & atom.attachment)
        if in_attachment >= 2:
            t = sum(popcount(adj[v] & outside) for v in range(n) if (in_atom >> v) & 1)
            deficiency = sum(degree - boundary(adj, comp) for comp in comps if comp & atom.vertices == 0)
            require(deficiency >= degree - atom.boundary_edges + t - 2,
                    f"Proposition C, inequality of the first alternative fails: {where}")
        else:
            require(subset & outside == 0 and in_attachment == 0 and not atom.complement_connected
                    and popcount(atom.attachment) >= 4 and atom.boundary_edges >= degree - 2,
                    f"Proposition C fails: {where}")
        if atom.complement_connected or popcount(atom.attachment) <= 3:
            local = len(components(reduced, atom.vertices & ~subset))
            require(in_attachment >= 2 and local >= popcount(in_atom) + 2 - in_attachment,
                    f"Corollary 6 fails: {where}")
    return witnesses


def check_steps(n: int, adj: list[int], degree: int, atom: Atom, x: int, y: int) -> int:
    """Steps 0 to 4 and the final count for one atom and one edge xy inside it.

    Returns the number of vertex sets examined."""
    full = (1 << n) - 1
    reduced = delete_edge(adj, x, y)
    ends = (1 << x) | (1 << y)
    applies = popcount(atom.attachment & ~ends) <= 1
    outside_and_attachment = (full & ~atom.vertices) | atom.attachment
    examined = 0
    for subset in range(full + 1):
        if subset & ends:
            continue
        examined += 1
        comps = components(reduced, full & ~subset)
        pieces = sum(1 for comp in comps if comp & atom.vertices)
        type_b = len(comps) - pieces
        in_atom = subset & atom.vertices
        outside = subset & ~atom.vertices
        attachment_in_subset = subset & atom.attachment
        t = sum(popcount(adj[v] & ~atom.vertices) for v in range(n) if (in_atom >> v) & 1)
        where = f"edge {x}-{y}, S={subset:b}, atom={atom.vertices:b}"
        if not in_atom:
            comp_x = next(comp for comp in comps if (comp >> x) & 1)
            require((comp_x >> y) & 1 == 1, f"step 0 fails: {where}")
        else:
            require(degree * pieces <= degree * popcount(in_atom) + atom.boundary_edges + 2 - 2 * t,
                    f"step 1 fails: {where}")
        if type_b >= 1:
            require(type_b + 1 <= popcount(outside) + popcount(attachment_in_subset),
                    f"step 2 fails: {where}")
        together = any(comp & outside_and_attachment == outside_and_attachment for comp in comps)
        if in_atom and not attachment_in_subset and not outside and together:
            require(pieces <= popcount(in_atom), f"step 3 fails: {where}")
        if (not attachment_in_subset and not outside
                and (atom.complement_connected or popcount(atom.attachment) <= 3)):
            require(together, f"step 4 fails: {where}")
        if applies and len(comps) >= 2:
            require(len(comps) <= popcount(subset), f"final count fails: {where}")
    return examined


@dataclass
class Report:
    graphs: int = 0
    skipped: int = 0
    not_one_tough: int = 0
    checked: int = 0
    without_small_set: int = 0
    atoms: int = 0
    atom_edges_covered: int = 0
    critical: int = 0
    all_edges_critical: int = 0
    critical_inside_atoms: int = 0
    witnesses: int = 0
    atoms_with_atom_complement: int = 0
    step_sets: int = 0
    atoms_by_boundary: dict[int, int] = field(default_factory=dict)


def check_graph(text: str, report: Report, steps: bool) -> None:
    """Checks one graph and adds its counts to the report."""
    n, adj = parse_graph6(text)
    report.graphs += 1
    degrees = {popcount(mask) for mask in adj}
    if len(degrees) != 1 or min(degrees) < 3:
        report.skipped += 1
        return
    degree = degrees.pop()
    if not is_one_tough(n, adj):
        report.not_one_tough += 1
        return
    report.checked += 1
    critical = set(critical_edges(n, adj))
    edges = edges_of(n, adj)
    report.critical += len(critical)
    if len(critical) == len(edges):
        report.all_edges_critical += 1
    atoms, small_count = atoms_of(n, adj, degree)
    if small_count == 0:
        report.without_small_set += 1
        require(not critical, f"Theorem B fails: {text}")
        return
    require(any(atom.complement_connected for atom in atoms), f"Lemma D fails: {text}")
    for atom in atoms:
        report.atoms += 1
        report.atoms_with_atom_complement += atom.complement_is_atom
        report.atoms_by_boundary[atom.boundary_edges] = report.atoms_by_boundary.get(atom.boundary_edges, 0) + 1
        for v in range(n):
            if (atom.vertices >> v) & 1:
                require(2 * popcount(adj[v] & ~atom.vertices) <= atom.boundary_edges, f"Lemma E fails: {text}")
        for x, y in edges:
            if not ((atom.vertices >> x) & 1 and (atom.vertices >> y) & 1):
                continue
            ends = (1 << x) | (1 << y)
            if popcount(atom.attachment & ~ends) <= 1:
                report.atom_edges_covered += 1
                require((x, y) not in critical, f"Theorem A fails at edge {x}-{y}: {text}")
            if (x, y) in critical:
                report.critical_inside_atoms += 1
                require(not (atom.complement_is_atom and atom.boundary_edges >= 3),
                        f"Proposition F fails at edge {x}-{y}: {text}")
                report.witnesses += check_witnesses(n, adj, degree, atom, x, y)
            if steps:
                report.step_sets += check_steps(n, adj, degree, atom, x, y)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--steps", action="store_true", help="also check every step of the proof")
    args = parser.parse_args()
    report = Report()
    try:
        for line in sys.stdin:
            if line.strip():
                check_graph(line, report, args.steps)
    except VerificationFailure as failure:
        print(f"FAIL {failure}")
        return 1
    print(f"graphs={report.graphs} skipped_not_regular_or_degree_below_3={report.skipped} "
          f"not_one_tough={report.not_one_tough} checked={report.checked} "
          f"without_small_set={report.without_small_set} atoms={report.atoms} "
          f"atom_edges_covered={report.atom_edges_covered} critical_edges={report.critical} "
          f"critical_edges_inside_atoms={report.critical_inside_atoms} witnesses={report.witnesses} "
          f"atoms_with_atom_complement={report.atoms_with_atom_complement} "
          f"graphs_with_all_edges_critical={report.all_edges_critical} step_sets={report.step_sets} failures=0")
    for size in sorted(report.atoms_by_boundary):
        print(f"atoms boundary_edges={size} count={report.atoms_by_boundary[size]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
