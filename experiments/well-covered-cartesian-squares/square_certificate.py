"""Certificates that the Cartesian square of a graph is not well-covered.

A graph is well-covered when all its maximal independent sets have the same size.
The theorem in README.md says that the Cartesian square of a finite graph G is
well-covered exactly when every component of G is complete.  `certificate` follows
the proof: for a graph with an induced path on three vertices it returns two
maximal independent sets of the square that have different sizes, together with
the step of the proof that produced them.  `is_maximal_independent` checks such a
set directly from the definition and shares no code with the construction.
`colouring_set` builds the sets of the README section on a necessary condition.

Graphs are lists of neighbour bitmasks: bit w of adj[v] is set when v and w are
adjacent.  A region is a bitmask of vertices; every function works inside the
subgraph induced by its region.  Vertices of the square are pairs (u, v).
"""


class ProofGap(Exception):
    """The graph has none of the structures that the proof says must occur."""


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def is_cluster_graph(adj, region):
    """True when no three vertices of the region induce a path."""
    for y in bits(region):
        around = adj[y] & region
        for x in bits(around):
            if around & ~adj[x] & ~(1 << x):
                return False
    return True


def maximal_independent_sets(adj, region):
    """All maximal independent subsets of the region, as bitmasks."""
    found = []

    def extend(chosen, candidates, excluded):
        if not candidates:
            if not excluded:
                found.append(chosen)
            return
        # Every maximal independent set contains the pivot or one of its neighbours.
        branch = candidates
        for pivot in bits(candidates | excluded):
            option = candidates & (adj[pivot] | 1 << pivot)
            if bin(option).count("1") < bin(branch).count("1"):
                branch = option
        for v in bits(branch):
            low = 1 << v
            extend(chosen | low, candidates & ~adj[v] & ~low, excluded & ~adj[v])
            candidates ^= low
            excluded |= low

    extend(0, region, 0)
    return found


def product(first, second):
    return {(u, v) for u in bits(first) for v in bits(second)}


def adjacent(adj, p, q):
    """Adjacency in the Cartesian square."""
    return (p[0] == q[0] and adj[p[1]] >> q[1] & 1 == 1) or (
        p[1] == q[1] and adj[p[0]] >> q[0] & 1 == 1
    )


def is_maximal_independent(adj, region, chosen):
    """Check from the definition that `chosen` is a maximal independent set of the
    Cartesian square of the subgraph induced by the region."""
    chosen = set(chosen)
    inside = [(u, v) for u in bits(region) for v in bits(region)]
    if not chosen <= set(inside):
        return False
    for p in chosen:
        for q in chosen:
            if adjacent(adj, p, q):
                return False
    for p in inside:
        if p not in chosen and not any(adjacent(adj, p, q) for q in chosen):
            return False
    return True


def greedy_extension(adj, candidates, start):
    """Add candidates in order to `start` while the set stays independent."""
    rows, columns = {}, {}
    for (u, v) in start:
        rows[u] = rows.get(u, 0) | 1 << v
        columns[v] = columns.get(v, 0) | 1 << u
    added = set()
    for (u, v) in candidates:
        if rows.get(u, 0) >> v & 1:
            continue
        if rows.get(u, 0) & adj[v] or columns.get(v, 0) & adj[u]:
            continue
        rows[u] = rows.get(u, 0) | 1 << v
        columns[v] = columns.get(v, 0) | 1 << u
        added.add((u, v))
    return added


def first_fit_colouring(adj, region):
    """Colours 0, 1, 2, ... given in label order: every vertex of the region gets the
    smallest colour that none of its smaller neighbours in the region has."""
    colour = {}
    for v in bits(region):
        used = {colour[w] for w in bits(adj[v] & region & ((1 << v) - 1))}
        colour[v] = next(c for c in range(len(used) + 1) if c not in used)
    return colour


def colouring_set(adj, region, first, second):
    """The set first x second together with the pairs outside it whose first-fit
    colours agree.  It is a maximal independent set of the square for any two
    maximal independent sets `first` and `second`, cluster graphs or not."""
    left = first_fit_colouring(adj, region & ~first)
    right = first_fit_colouring(adj, region & ~second)
    return product(first, second) | {(u, v) for u in left for v in right if left[u] == right[v]}


def expect(condition, message):
    if not condition:
        raise ProofGap(message)


def swap_certificate(adj, region, base, centre, first, second):
    """Lemma 2 of README.md.  `base` is an independent set of the square that contains
    `centre`; `first` and `second` are non-adjacent neighbours of `centre`, and each of
    their other neighbours has a neighbour in `base`.  Returns a maximal independent
    set that contains `base`, and a larger one."""
    expect(centre in base, "the centre is not in the base set")
    expect(adjacent(adj, centre, first) and adjacent(adj, centre, second), "a swapped pair is not a neighbour of the centre")
    expect(first != second and not adjacent(adj, first, second), "the swapped pairs are equal or adjacent")
    expect(not any(adjacent(adj, p, q) for p in base for q in base), "the base set is not independent")
    for corner in (first, second):
        for other in product(region, region):
            if adjacent(adj, corner, other) and other != centre:
                expect(any(adjacent(adj, other, q) for q in base), "a neighbour of a swapped pair is not covered by the base set")
    everything = sorted(product(region, region))
    smaller = base | greedy_extension(adj, everything, base)
    start = (smaller - {centre}) | {first, second}
    larger = start | greedy_extension(adj, everything, start)
    return smaller, larger


def pendant_certificate(adj, region, leaf, stem, other):
    """Lemma 3: `leaf` has the single neighbour `stem`, and `stem` has the further
    neighbour `other`."""
    base = {(stem, leaf), (leaf, other)} | {(w, w) for w in bits(adj[stem] & region) if w != leaf}
    return swap_certificate(adj, region, base, (stem, leaf), (leaf, leaf), (stem, stem))


def twin_certificate(adj, region, x0, x1, y0, y1):
    """Lemma 4: x0 ~ y0, every neighbour of x0 is a neighbour of x1, every neighbour
    of y0 is a neighbour of y1, and the neighbourhoods of x0 and y0 are independent."""
    base = {(x0, y0)}
    base |= {(w, x0) for w in bits(adj[y0] & region) if w != x0}
    base |= {(y0, w) for w in bits(adj[x0] & region) if w != y0}
    return swap_certificate(adj, region, base, (x0, y0), (x0, x0), (y0, y0))


def degree_two_certificate(adj, region, far, a, u, v, b):
    """Lemma 5: a path far - a - u - v - b in which u and v have no other neighbours,
    a differs from b, and far differs from u."""
    base = {(u, u), (v, b), (b, a), (far, v)}
    return swap_certificate(adj, region, base, (u, u), (v, u), (u, v))


def lemma_configurations(adj, region):
    """Every way in which Lemma 3, 4 or 5 applies inside the region, as pairs
    (function, arguments)."""

    def around(v):
        return adj[v] & region

    def independent(mask):
        return all(mask & adj[w] == 0 for w in bits(mask))

    for leaf in bits(region):
        if bin(around(leaf)).count("1") == 1:
            (stem,) = bits(around(leaf))
            for other in bits(around(stem) & ~(1 << leaf)):
                yield pendant_certificate, (leaf, stem, other)
    for x0 in bits(region):
        for y0 in bits(around(x0)):
            if not (independent(around(x0)) and independent(around(y0))):
                continue
            for x1 in bits(around(y0) & ~(1 << x0)):
                if around(x0) & ~around(x1):
                    continue
                for y1 in bits(around(x0) & ~(1 << y0)):
                    if around(y0) & ~around(y1) == 0:
                        yield twin_certificate, (x0, x1, y0, y1)
    for u in bits(region):
        for v in bits(around(u)):
            if bin(around(u)).count("1") == 2 and bin(around(v)).count("1") == 2:
                (a,) = bits(around(u) & ~(1 << v))
                (b,) = bits(around(v) & ~(1 << u))
                if a != b:
                    for far in bits(around(a) & ~(1 << u)):
                        yield degree_two_certificate, (far, a, u, v, b)


def certificate(adj, region=None):
    """None when the region induces a disjoint union of complete graphs.  Otherwise
    a triple (first set, second set, step): two maximal independent sets of the
    Cartesian square with different sizes and the name of the proof step used."""
    if region is None:
        region = (1 << len(adj)) - 1
    if is_cluster_graph(adj, region):
        return None

    # Step 1: some complement G - I still contains an induced path; recurse into it.
    for chosen in maximal_independent_sets(adj, region):
        rest = region & ~chosen
        if not is_cluster_graph(adj, rest):
            first, second, _ = certificate(adj, rest)
            corner = product(chosen, chosen)
            return corner | first, corner | second, "smaller graph"

    def around(v):
        return adj[v] & region

    def degree(v):
        return bin(around(v)).count("1")

    # Step 3: a vertex of degree one whose neighbour has a second neighbour.
    for leaf in bits(region):
        if degree(leaf) == 1:
            (stem,) = bits(around(leaf))
            if degree(stem) >= 2:
                other = min(w for w in bits(around(stem)) if w != leaf)
                first, second = pendant_certificate(adj, region, leaf, stem, other)
                return first, second, "pendant vertex"

    # Steps 4 and 5: the centres of induced paths have independent neighbourhoods,
    # and their neighbours are centres again.
    centres = [y for y in bits(region) if any(around(y) & ~adj[x] & ~(1 << x) for x in bits(around(y)))]
    expect(centres, "no centre of an induced path")
    for y in centres:
        for x in bits(around(y)):
            expect(around(y) & adj[x] == 0, "a centre of an induced path lies in a triangle")
            expect(x in centres, "a neighbour of a centre is not a centre")

    # Steps 6 and 7: two centres with two common neighbours are twins.
    for x0 in centres:
        for x1 in centres:
            common = around(x0) & around(x1)
            if x0 < x1 and bin(common).count("1") >= 2:
                y0, y1 = list(bits(common))[:2]
                expect(around(x0) == around(x1), "two centres with two common neighbours are not twins")
                expect(around(y0) == around(y1), "their common neighbours are not twins")
                first, second = twin_certificate(adj, region, x0, x1, y0, y1)
                return first, second, "twin vertices"

    # Steps 8 and 9: every centre has degree two.
    u = centres[0]
    expect(degree(u) == 2, "a centre has degree above two")
    a, v = bits(around(u))
    expect(degree(v) == 2 and degree(a) == 2, "a neighbour of a centre has degree above two")
    (b,) = bits(around(v) & ~(1 << u))
    (far,) = bits(around(a) & ~(1 << u))
    first, second = degree_two_certificate(adj, region, far, a, u, v, b)
    return first, second, "two adjacent vertices of degree two"
