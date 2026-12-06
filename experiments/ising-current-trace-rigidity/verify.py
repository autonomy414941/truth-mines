"""Exact local current sectors, gluing cancellations, and the partition quotient."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def partitions(size):
    blocks = [()]
    for i in range(size):
        vertex = 1 << i
        updated = []
        for part in blocks:
            updated.append(part + (vertex,))
            for j, block in enumerate(part):
                updated.append(part[:j] + (block | vertex,) + part[j + 1:])
        blocks = updated
    return blocks


def even_on_blocks(part, mask):
    return all((block & mask).bit_count() % 2 == 0 for block in part)


def merge(part, indices):
    merged = sum(part[i] for i in indices)
    return tuple(sorted([b for i, b in enumerate(part) if i not in indices] + [merged]))


def test_partitions():
    relations = 0
    cuts_tested = 0
    for size in range(2, 7):
        universe = 2 ** size
        for source_count in range(0, size + 1, 2):
            source = (1 << source_count) - 1
            masks = [a for a in range(universe)
                     if a.bit_count() % 2 == 0 and a <= (a ^ source)]
            admissible = [tuple(sorted(p)) for p in partitions(size)
                          if even_on_blocks(p, source)]
            cuts = [p for p in admissible if len(p) <= 2]
            require(len(cuts) == len(masks), "cut/character cardinality")
            # Base four packs indicators without carries when three values are summed.
            encoded = {p: sum(4 ** i for i, a in enumerate(masks)
                              if even_on_blocks(p, a)) for p in admissible}
            for i, a in enumerate(masks):
                for b in masks[i:]:
                    inner = sum((-1) ** ((p[0] & (a ^ b)).bit_count()) for p in cuts)
                    require(inner == (len(cuts) if a == b else 0), "character pairing")
                    cuts_tested += 1
            for p in admissible:
                for triple in combinations(range(len(p)), 3):
                    merged = merge(p, triple)
                    pairs = [merge(p, pair) for pair in combinations(triple, 2)]
                    require(encoded[merged] + 2 * encoded[p] == sum(encoded[q] for q in pairs),
                            "physical relation against all parity functions")
                    relations += 1
            obstructed = any(len(p) == 3 for p in admissible)
            require(obstructed == (size - source_count // 2 > 2), "all-connected threshold")
            if size == source_count == 6:
                require((len(admissible), len(cuts)) == (31, 16), "six-source dimension")
    return cuts_tested, relations


PORTS = (1, 2, 4)
TRIANGLE = ((1, 2), (2, 4), (4, 1))
STAR = tuple((8, i) for i in PORTS)
SECTORS = (0, 3, 5, 6)


def port_partition(edges, occupied):
    blocks = [1, 2, 4, 8]
    for flag, (a, b) in zip(occupied, edges):
        if flag:
            joined = [block for block in blocks if block & (a | b)]
            blocks = [block for block in blocks if block not in joined] + [sum(joined)]
    return tuple(sorted(block & 7 for block in blocks if block & 7))


def port_sectors(edges, squares, pair_weight):
    """Group both parity subgraphs, then expose the edges even in both currents."""
    odd = []
    for bits in product((0, 1), repeat=3):
        boundary = 0
        for take, (a, b) in zip(bits, edges):
            if take:
                boundary ^= a | b
        if boundary < 8:
            odd.append((bits, boundary, pair_weight(bits, boundary)))
    vacuum = sum(weight for _, source, weight in odd if not source)
    sectors = {(b, d): Counter() for b in SECTORS for d in SECTORS}
    for (first, b, u), (second, d, v) in product(odd, repeat=2):
        forced = [a or c for a, c in zip(first, second)]
        free = [i for i in range(3) if not forced[i]]
        for fill in product((0, 1), repeat=len(free)):
            occupied = forced.copy()
            weight = u * v / vacuum ** 2
            for i, filled in zip(free, fill):
                occupied[i] = filled
                weight *= squares[i] if filled else 1 - squares[i]
            sectors[b, d][port_partition(edges, occupied)] += weight
    return sectors


def test_surgery():
    local_checks = gluing_checks = 0
    parts = [tuple(sorted(p)) for p in partitions(3)]
    signed = {p: {1: 1, 2: -1, 3: 2}[len(p)] for p in parts}
    for x, y, z in product((Q(1, 5), Q(1, 2), Q(3, 4)), repeat=3):
        h = 1 + x * y * z
        ab, bc, ca = (x + y * z) / h, (y + x * z) / h, (z + x * y) / h
        ratios = {0: Q(1), 3: ab, 6: bc, 5: ca}
        star = port_sectors(STAR, (ab * ca / bc, ab * bc / ca, bc * ca / ab),
                            lambda bits, boundary: ratios[boundary])
        tri = port_sectors(TRIANGLE, (x*x, y*y, z*z),
                           lambda bits, boundary: prod(t for t, use in zip((x, y, z), bits)
                                                       if use))
        delta = x*y*z * (1-x*x) * (1-y*y) * (1-z*z) / h**3
        for b, d in product(SECTORS, repeat=2):
            for p in parts:
                expected = delta * signed[p] if b == d and even_on_blocks(p, b) else 0
                require(tri[b, d][p] - star[b, d][p] == expected, "sector difference")
                local_checks += 1
        if x == y == z == Q(1, 2):
            require(tri[0, 0][(7,)] == Q(1, 3) and star[0, 0][(7,)] == Q(8, 27),
                    "isolated and six-sourced-leaf benchmarks")
            require(tri[3, 3][(7,)] != star[3, 3][(7,)], "equal nonempty sectors matter")
            require(tri[0, 0][(1, 2, 4)] > star[0, 0][(1, 2, 4)], "separated-event control")
        for outside in parts:
            correction = Counter()
            for p in parts:
                edges = []
                for block in outside + p:
                    vertices = [i for i in PORTS if i & block]
                    edges.extend(zip(vertices, vertices[1:]))
                result = port_partition(edges, [True] * len(edges))
                for b in SECTORS:
                    if even_on_blocks(outside, b):
                        correction[result] += tri[b, b][p] - star[b, b][p]
            for p in parts:
                require(correction[p] == (delta * signed[p] if len(outside) == 3 else 0),
                        "gluing after matching parity on both sides")
                gluing_checks += 1
    return local_checks, gluing_checks


if __name__ == "__main__":
    local, glued = test_surgery()
    cuts, relations = test_partitions()
    print(f"PASS: {local} local sector identities, {glued} gluing identities, "
          f"{cuts} character pairings and {relations} three-block relations; controls passed.")
