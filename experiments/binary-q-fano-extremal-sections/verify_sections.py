"""Check the two focal bounds and the GL(6,2) classification from scratch.

Points are nonzero six-bit vectors. The two fixed points are P and Q.
The four remaining bits coordinatize the intersection of their hyperplanes.
Only the eight classes and a spanning example are supplied.
No search tree or group library is trusted.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


P, Q = 1, 8
AXES = (2, 16, 4, 32)
POINTS = range(1, 64)
PAIR_MASK = P | Q
U_MASK = sum(AXES)
U = tuple(x for x in range(64) if not x & PAIR_MASK)


def span(vectors):
    result = {0}
    for v in vectors:
        result.update([v ^ x for x in result])
    return frozenset(result)


def plane(basis):
    check(len(basis) == 3 and all(x in POINTS for x in basis), "bad plane basis")
    points = span(basis) - {0}
    check(len(points) == 7, "dependent plane basis")
    return points


def dot(x, y):
    return (x & y).bit_count() % 2


def swap_halves(x):
    return (x >> 3) | ((x & 7) << 3)


PLANES = sorted({plane(t) for t in combinations(POINTS, 3) if t[0] ^ t[1] != t[2]},
                key=sorted)
INDEX = {b: i for i, b in enumerate(PLANES)}
KERNEL = {f: frozenset(x for x in POINTS if not dot(x, f)) for f in POINTS}
THROUGH = {x: [i for i, b in enumerate(PLANES) if x in b] for x in POINTS}


@cache
def conflicts(i):
    """Plane IDs forbidden by a different plane containing the same line."""
    return frozenset(j for j, b in enumerate(PLANES) if i != j and len(PLANES[i] & b) > 1)


def degree(blocks):
    counts = [0] * 64
    for i in blocks:
        for x in PLANES[i]:
            counts[x] += 1
    return counts


def section_data(blocks, expected=15):
    """Verify the original axioms and compare both definitions of a focus."""
    check(len(blocks) == 45 and degree(blocks)[1:] == [5] * 63, "wrong point degrees")
    check(all(blocks.isdisjoint(conflicts(i)) for i in blocks), "repeated line")
    beta = {}
    stars = {}
    for f, flat in KERNEL.items():
        inner = [PLANES[i] for i in blocks if PLANES[i] <= flat]
        check(len(inner) == 5, "wrong inner count")
        for p in frozenset.intersection(*inner):
            check(p not in beta, "repeated focus")
            beta[p] = f
        for p in flat:
            if all(PLANES[i] <= flat for i in blocks if p in PLANES[i]):
                check(p not in stars, "multiple supporting hyperplanes")
                stars[p] = f
    check(stars == beta and len(stars) == len(set(beta.values())) == expected,
          f"expected exactly {expected} foci and beta-flats")
    return stars


def basis_maps(domain_basis, codomain):
    """All linear isomorphisms from the given basis to a space of equal size."""
    for images in permutations(sorted(set(codomain) - {0}), len(domain_basis)):
        table = {0: 0}
        for v, w in zip(domain_basis, images):
            if w in table.values():
                break
            table.update({x ^ v: y ^ w for x, y in table.items()})
        else:
            yield table


@cache
def gl_four():
    group = list(basis_maps(AXES, U))
    check(len(group) == 20160, "incomplete GL(4,2)")
    return group


def threshold(space):
    # Seek a spanning twelve-set in dimension six, a fifteen-set otherwise.
    return 12 if len(space) == 64 else 15


def models():
    """Cover every alternating matrix on T = U intersect span(foci).

    First choose a basis of U starting with a basis of T. On the first
    d axes we check coverage of all upper triangles by changes of basis.
    The unused axes extend every basis change to U.
    """
    for d in (2, 3, 4):
        basis = AXES[:d]
        space = span(basis)
        pairs = list(combinations(basis, 2))
        covered = set()
        for rank in range(0, d + 1, 2):
            mask = P | Q | sum(basis[:rank])

            def entries(g):
                return tuple(dot(swap_halves(g[x] & mask), g[y]) for x, y in pairs)

            original = entries({x: x for x in basis})
            stabilizer = []
            for g in gl_four():
                if all(g[x] in space for x in basis):
                    values = entries(g)
                    covered.add(values)
                    if values == original:
                        stabilizer.append(g)
            # All nonzero extensions to H of the prescribed rows on F.
            focal_span = span((P, Q, *basis))
            labels = [(p, f) for p in sorted(focal_span - {0}) for f in POINTS
                      if all(dot(f, y) == dot(swap_halves(p & mask), y)
                             for y in (P, Q, *basis))]
            if len({f for _, f in labels}) >= threshold(focal_span):
                yield d + 2, rank + 2, focal_span, labels, stabilizer
        check(len(covered) == 2 ** len(pairs), "missing alternating matrix")


@cache
def stars(p, f):
    """Partition ker(f) minus 0,p by the planes through p minus 0,p."""
    check(p in KERNEL[f], "point outside supporting hyperplane")
    parts = {i: PLANES[i] - {p} for i in THROUGH[p] if PLANES[i] <= KERNEL[f]}

    def partitions(left):
        if not left:
            yield frozenset()
            return
        x = min(left)
        for i in THROUGH[x]:
            if i in parts and parts[i] <= left:
                for rest in partitions(left - parts[i]):
                    yield rest | {i}

    result = list(partitions(KERNEL[f] - {p}))
    check(len(result) == len(set(result)) == 56, "spread count")
    return result


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(labels):
    vertices = [(p, f, s) for p, f in labels for s in stars(p, f)]
    on_point, on_flat, on_plane = Counter(), Counter(), Counter()
    for i, (p, f, s) in enumerate(vertices):
        on_point[p] |= 1 << i
        on_flat[f] |= 1 << i
        for b in s:
            on_plane[b] |= 1 << i
    forbidden = [0] * len(PLANES)
    for b in range(len(PLANES)):
        for c in conflicts(b):
            forbidden[b] |= on_plane[c]
    neighbors = []
    for p, f, s in vertices:
        bad = on_point[p] | on_flat[f]
        for b in s:
            bad |= forbidden[b]
        neighbors.append(((1 << len(vertices)) - 1) ^ bad)
    return vertices, neighbors


def anchor_orbits(vertices, neighbors, group):
    """Cover all compatible ordered choices at P and Q by explicit images."""
    left = {s: i for i, (p, f, s) in enumerate(vertices) if (p, f) == (P, Q)}
    right = {s: i for i, (p, f, s) in enumerate(vertices) if (p, f) == (Q, P)}
    unseen = {(i, j) for i in left.values() for j in right.values()
              if (neighbors[i] >> j) & 1}
    check(len(unseen) == 1680, "anchor count")
    while unseen:
        i, j = min(unseen)
        yield i, j
        for g in group:
            def image(s):
                return frozenset(INDEX[frozenset((x & PAIR_MASK) ^ g[x & U_MASK] for x in PLANES[b])]
                                 for b in s)
            unseen.discard((left[image(vertices[i][2])], right[image(vertices[j][2])]))


def branch_vertices(neighbors, pool, need):
    """Remove at most need-1 independent sets. Every need-clique meets the rest."""
    rest = pool
    for _ in range(need - 1):
        available = rest
        while available:
            bit = available & -available
            i = bit.bit_length() - 1
            rest ^= bit
            available ^= bit
            available &= ~neighbors[i]
        if not rest:
            return
    for i in bits(rest):
        pool ^= 1 << i
        common = pool & neighbors[i]
        if common.bit_count() >= need - 1:
            yield i, common


def completions(blocks, counts):
    """Every completion must cover the first point still below degree five."""
    if len(blocks) == 45:
        yield blocks
        return
    p = next(x for x in POINTS if counts[x] < 5)
    for i in THROUGH[p]:
        if i in blocks or not blocks.isdisjoint(conflicts(i)):
            continue
        if all(counts[x] < 5 for x in PLANES[i]):
            updated = counts.copy()
            for x in PLANES[i]:
                updated[x] += 1
            yield from completions(blocks | {i}, updated)


def spanning_weights(labels, vertices):
    """Count the planes in each star on which the alternating form is nonzero."""
    # When F = H, every row is determined, including the zero rows that
    # cannot occur as labels. No extension off F is needed.
    rows = dict(labels)
    check(len(rows) == len(labels), "ambiguous row on the full space")
    nonisotropic = {i for i, b in enumerate(PLANES)
                    if any(dot(rows.get(x, 0), y) for x in b for y in b)}
    return [len(s & nonisotropic) for _, _, s in vertices]


def enumerate_sections(focal_span, labels, group, all_anchors):
    size = threshold(focal_span)
    vertices, neighbors = graph(labels)
    solutions = set()
    orbits = 0

    def search(pool, points, blocks, counts):
        if len(points) == size:
            if span(points) == focal_span:
                for section in completions(blocks, counts):
                    check(size == 15, "twelve spanning foci")
                    solutions.add(section)
            return
        for i, common in branch_vertices(neighbors, pool, size - len(points)):
            p, _, star = vertices[i]
            extra = star - blocks
            if len(blocks) + len(extra) > 45:
                continue
            updated = counts.copy()
            for b in extra:
                for x in PLANES[b]:
                    updated[x] += 1
            if max(updated) <= 5:
                search(common, points + (p,), blocks | extra, updated)

    weights = None
    if len(focal_span) == 64 and not all_anchors:
        weights = spanning_weights(labels, vertices)
    for i, j in anchor_orbits(vertices, neighbors, group):
        orbits += 1
        pool = neighbors[i] & neighbors[j]
        if weights is not None:
            # Choose P of maximum weight, then Q of maximum weight among
            # marked points outside ker(f_P). This set is nonempty since
            # the marked points span and f_P is nonzero.
            if weights[j] > weights[i]:
                continue
            pool = sum(1 << k for k in bits(pool)
                       if weights[k] <= (weights[j] if dot(Q, vertices[k][0]) else weights[i]))
        blocks = vertices[i][2] | vertices[j][2]
        search(pool, (P, Q), blocks, degree(blocks))
    for section in solutions:
        foci = section_data(section)
        check(span(foci) == focal_span and foci[P] == Q and foci[Q] == P,
              "wrong normalized result")
    return orbits, solutions


def read_planes(triples):
    check(len(triples) == 45, "certificate row length")
    return frozenset(INDEX[plane(tuple(map(int, t.split(','))))] for t in triples)


def read_classes(text):
    rows = []
    for line in text.splitlines():
        dim, order, *triples = line.split()
        blocks = read_planes(triples)
        foci = section_data(blocks)
        check(len(span(foci)) == 2 ** int(dim), "wrong focal dimension")
        # On a spanning set the pairing matrix has the rank of the form.
        matrix = [sum(dot(f, y) << i for i, y in enumerate(foci)) for f in foci.values()]
        check(len(span(matrix)) == 2 ** {4: 2, 5: 4}[int(dim)], "wrong focal rank")
        check(foci[P] == Q and foci[Q] == P, "wrong marked pair")
        rows.append((blocks, int(order)))
    return rows


def traces(blocks, p, q, coords):
    """Ordered spreads cut out on the common four-space, in given coordinates."""
    return tuple(frozenset(frozenset(coords[x] for x in PLANES[b] if x in coords)
                           for b in blocks if a in PLANES[b]) for a in (p, q))


def classify(rows, solutions):
    """Count all maps from each normalized solution to each representative.

    For a fixed representative, enumerate images a,b of P,Q and the linear
    maps on U matching the two spreads. Test all 45 planes under the resulting
    isomorphisms. A nonempty fiber has size equal to the automorphism order.
    """
    check(len(rows) == len({k for k, _ in rows}) == 8, "expected eight representatives")
    check(all(k in solutions for k, _ in rows), "representative missing from search")
    identity = {x: x for x in U}
    patterns = {traces(k, P, Q, identity) for k in solutions}
    # For each source pattern index the changes of coordinates by target pattern.
    changes = defaultdict(list)
    for pattern in patterns:
        for g in gl_four():
            key = tuple(frozenset(frozenset(g[x] for x in line) for line in spread)
                        for spread in pattern)
            changes[key].append(g)
    covered = set()
    for target, order in rows:
        foci = section_data(target)
        hits = Counter()
        for a, b in permutations(foci, 2):
            if b in KERNEL[foci[a]]:
                continue
            common = (KERNEL[foci[a]] & KERNEL[foci[b]]) | {0}
            base = next(basis_maps(AXES, common))
            coords = {v: x for x, v in base.items()}
            key = traces(target, a, b, coords)
            for g in changes[key]:
                # Invert the map, so that one full image identifies its source.
                inv = {base[g[x]] ^ y: x ^ z for x in U
                       for y, z in ((0, 0), (a, P), (b, Q), (a ^ b, P ^ Q))}
                check(len(inv) == 64, "singular transport")
                source = frozenset(INDEX[frozenset(inv[x] for x in PLANES[i])] for i in target)
                if source in solutions:
                    hits[source] += 1
        check(hits[target] == order > 0 and set(hits.values()) == {order},
              "wrong automorphism order")
        check(covered.isdisjoint(hits), "equivalent representatives")
        covered.update(hits)
    check(covered == solutions, "incomplete class list")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all-anchors", action="store_true",
                        help="also try every weight ordering of the spanning pair")
    args = parser.parse_args()
    check(len(PLANES) == 1395, "plane count")
    rows = read_classes(Path(__file__).with_name("classes.txt").read_text(encoding="ascii"))
    witness = read_planes(Path(__file__).with_name("spanning.txt").read_text(encoding="ascii").split())
    check(len(span(section_data(witness, 11))) == 64, "example fails to span")
    solutions = set()
    totals = {}
    for dim, rank, space, labels, group in models():
        orbits, found = enumerate_sections(space, labels, group, args.all_anchors)
        totals[dim, rank] = (orbits, len(found))
        solutions.update(found)
        print(f"dimension {dim}, rank {rank}: {orbits} anchor orbits, {len(found)} sections")
    check(totals == {(4, 2): (8, 240), (4, 4): (8, 0), (5, 4): (14, 64),
                     (6, 4): (8, 0), (6, 6): (9, 0)}, "unexpected search counts")
    check(len(solutions) == 304, "overlap between normalized families")
    classify(rows, solutions)
    print("Maximum 15 beta-flats, attained by eight GL(6,2) classes. Spanning maximum 11.")


if __name__ == "__main__":
    main()
