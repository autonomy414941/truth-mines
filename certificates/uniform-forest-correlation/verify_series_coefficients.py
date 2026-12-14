"""Check series substitution and negative coefficient bounds by enumeration."""

from collections import Counter, defaultdict
from itertools import combinations


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def submasks(mask):
    subset = mask
    while True:
        yield subset
        if subset == 0:
            return
        subset = (subset - 1) & mask


def is_forest(edges, selected):
    parent = {v: v for edge in edges for v in edge}

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    for i, (u, v) in enumerate(edges):
        if selected & (1 << i):
            a, b = root(u), root(v)
            if a == b:
                return False
            parent[a] = b
    return True


def rayleigh(edges):
    """Index each monomial by its support and its edges of multiplicity two."""
    states = [[] for _ in range(4)]
    for selected in range(1 << len(edges)):
        if is_forest(edges, selected):
            states[selected & 3].append(selected & ~3)

    def products(first, second):
        return Counter((a | b, a & b) for a in states[first] for b in states[second])

    result = products(1, 2)
    result.subtract(products(0, 3))
    return result


def compress(edges, support):
    incident = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        if (support | 3) & (1 << i):
            incident[u].append(i)
            incident[v].append(i)
    retained = set(edges[0] + edges[1]) | {
        v for v, indices in incident.items() if len(indices) != 2
    }
    core = list(edges[:2])
    paths = [1, 2]
    seen = 3
    for start in sorted(retained):
        for i in incident[start]:
            if seen & (1 << i):
                continue
            path = 0
            end = start
            while True:
                path |= 1 << i
                u, v = edges[i]
                end = v if end == u else u
                if end in retained:
                    break
                other, last = incident[end]
                i = last if other == i else other
            seen |= path
            core.append((start, end))
            paths.append(path)
    for i, edge in enumerate(edges):
        if (support & ~seen) & (1 << i):
            core.append(edge)
            paths.append(1 << i)
    return core, paths


def common_cycles(edges):
    """List simple cycles through both marks by extending paths from mark one."""
    source, target = edges[0]

    def paths(current, visited, mask):
        if current == target:
            if mask & 2:
                yield mask | 1
            return
        for i, (u, v) in enumerate(edges[1:], start=1):
            if current == v:
                u, v = v, u
            if current == u and v not in visited:
                yield from paths(v, visited | {v}, mask | (1 << i))

    return sorted(paths(source, {source}, 0))


def expanded_coefficients(edges, support):
    """Build the compressed polynomial and index choices of full paths."""
    core, paths = compress(edges, support)
    terms = rayleigh(core)
    projections = {
        subset: sum(1 << i for i, path in enumerate(paths) if subset & path == path)
        for subset in submasks(support)
    }
    return core, paths, terms, projections


def expansion_terms(support, doubled, terms, projections):
    singles = support ^ doubled
    for first in submasks(singles):
        a = projections[first | doubled]
        b = projections[(singles ^ first) | doubled]
        # The core coefficient already counts both orientations of a single full path.
        if b & ~a == 0:
            key = (a, b)
            yield key, terms[key]


def negative_assignments(edges, support, doubled, coeff, reduced):
    paths, terms, projections, cycle_for = reduced
    assigned = Counter()
    expanded = 0
    for (union, _), value in expansion_terms(support, doubled, terms, projections):
        expanded += value
        if value < 0:
            assigned[cycle_for[union]] -= value
    require(expanded == coeff, f"expanded coefficient mismatch: {(edges, support, doubled)}")
    long_paths = tightened = 0
    singles = support ^ doubled
    for cycle, magnitude in assigned.items():
        on_cycle = [path for i, path in enumerate(paths) if cycle & (1 << i)]
        cycle_edges = sum(on_cycle) & ~3
        surplus_edges = (support & ~cycle_edges).bit_count()
        surplus_singles = (singles & ~cycle_edges).bit_count()
        single_paths = sum(bool(path & singles) for path in on_cycle)
        detail = (edges, support, doubled, cycle)
        require(magnitude <= 2 ** (single_paths + surplus_singles), f"single-path bound failed: {detail}")
        require(surplus_edges + doubled.bit_count() >= 1, f"surplus/doubled count failed: {detail}")
        require(magnitude <= 4 * 8 ** surplus_edges, f"surplus-edge bound failed: {detail}")
        long_paths += any(path.bit_count() > 1 for path in on_cycle)
        tightened += singles.bit_count() > 2 + 3 * surplus_edges
    return long_paths, tightened


def reduce_support(edges, support):
    core, paths, terms, projections = expanded_coefficients(edges, support)
    witnesses = common_cycles(core)
    cycle_for = {
        union: next(c for c in witnesses if c & ~(union | 3) == 0)
        for (union, _), value in terms.items()
        if value < 0
    }
    return paths, terms, projections, cycle_for


def verify_long_path():
    """Check one negative coefficient by splitting its support into two forests."""
    chain = [0, *range(4, 15), 3]
    edges = [(0, 1), (2, 3), (0, 2), (1, 2), (1, 3)]
    edges.extend(zip(chain, chain[1:]))
    support = ((1 << len(edges)) - 1) & ~3
    edges.append((2, 15))
    coeff = 0
    for first in submasks(support):
        second = support ^ first
        coeff += is_forest(edges, first | 1) and is_forest(edges, second | 2)
        coeff -= is_forest(edges, first) and is_forest(edges, second | 3)
    require(coeff == -2, f"expected length-12 coefficient -2, got {coeff}")
    _, tightened = negative_assignments(edges, support, 0, coeff, reduce_support(edges, support))
    require(tightened > 0, "expected at least one tightened assignment bound")
    return tightened


def verify(edges, marks):
    edges = [edges[i] for i in marks] + [
        edge for i, edge in enumerate(edges) if i not in marks
    ]
    full_support = ((1 << len(edges)) - 1) & ~3
    direct = rayleigh(edges)
    core, _, terms, projections = expanded_coefficients(edges, full_support)
    for support in submasks(full_support):
        for doubled in submasks(support):
            expanded = sum(
                value for _, value in expansion_terms(support, doubled, terms, projections)
            )
            require(direct[support, doubled] == expanded, f"direct/expanded mismatch: {(edges, support, doubled)}")

    for cycle in common_cycles(edges):
        require(direct[cycle & ~3, 0] == 1, f"common cycle coefficient != 1: {(edges, cycle)}")

    negative_terms = 0
    charges_on_long_paths = 0
    reduced = {}
    for (support, doubled), coeff in direct.items():
        if coeff >= 0:
            continue
        negative_terms += 1
        if support not in reduced:
            reduced[support] = reduce_support(edges, support)
        count, _ = negative_assignments(edges, support, doubled, coeff, reduced[support])
        charges_on_long_paths += count
    return 3 ** full_support.bit_count(), negative_terms, charges_on_long_paths, core


def main():
    complete = list(combinations(range(4), 2))
    opposite = (0, 5)
    subdivided = [edge for edge in complete if edge != (0, 2)] + [(0, 4), (4, 2)]
    twice = [edge for edge in subdivided if edge != (0, 3)] + [(0, 7), (7, 3)]
    cases = [(complete, pair) for pair in combinations(range(6), 2)]
    cases += [
        (subdivided, (0, 4)),
        (twice, (0, 3)),
        (subdivided + [(1, 5), (5, 6), (6, 1)], (0, 4)),
        (subdivided + [(0, 2), (1, 5)], (0, 4)),
        (complete + [(4, 5), (5, 6), (6, 4)], opposite),
        ([(0, 1), (2, 3), (1, 2), (3, 4), (4, 0), (2, 5)], (0, 1)),
    ]
    polynomials = negatives = long_paths = 0
    loop_seen = parallel_seen = False
    for edges, marks in cases:
        count, negative, long_charges, core = verify(edges, marks)
        polynomials += count
        negatives += negative
        long_paths += long_charges
        loop_seen |= any(u == v for u, v in core)
        parallel_seen |= len({tuple(sorted(edge)) for edge in core}) < len(core)
    require(
        negatives > 0 and long_paths > 0 and loop_seen and parallel_seen,
        "series verification did not cover expected negative, long-path, loop, and parallel cases",
    )
    print(f"{len(cases)} marked graphs, {polynomials} coefficients, {negatives} negative coefficients")
    print(f"{long_paths} assignments to cycles with compressed paths of length greater than one")
    tightened = verify_long_path()
    print(f"Length-12 path: exact agreement and {tightened} assignment bound using compression")


if __name__ == "__main__":
    main()
