"""Check the three upper bounds and both witnesses, or print the selected witness."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path


def components(edges):
    """Partition edges by connected components of their vertex incidence graph."""
    neighbors = defaultdict(set)
    for edge in edges:
        for point in edge:
            neighbors[point].update(edge)
    remaining = set(neighbors)
    while remaining:
        stack = [remaining.pop()]
        points = set(stack)
        while stack:
            unseen = neighbors[stack.pop()] & remaining
            stack.extend(unseen)
            points.update(unseen)
            remaining.difference_update(unseen)
        yield [edge for edge in edges if edge[0] in points]


def matching_size(edges):
    """Sum exact packing numbers over components, branching on one vertex."""
    total = 0
    for component in components(edges):
        points = sorted({x for e in component for x in e})
        point_bits = {x: 1 << i for i, x in enumerate(points)}
        incident = defaultdict(list)
        for edge in component:
            mask = sum(point_bits[x] for x in edge)
            for x in edge:
                incident[point_bits[x]].append(mask)

        @lru_cache(None)
        def packing(available):
            if not available:
                return 0
            bit = available & -available
            best = packing(available ^ bit)
            for mask in incident[bit]:
                if available & mask == mask:
                    best = max(best, 1 + packing(available ^ mask))
            return best

        total += packing((1 << len(points)) - 1)
    return total


def core_maxima(triples):
    """Largest number of petals for each possible core size 0, 1 and 2."""
    if len(set(triples)) != len(triples):
        raise ValueError("repeated triple")
    links = defaultdict(list)
    pair_degrees = Counter()
    for triple in triples:
        if tuple(sorted(set(triple))) != triple or len(triple) != 3:
            raise ValueError("expected three distinct points in increasing order")
        for point in triple:
            links[point].append(tuple(x for x in triple if x != point))
        pair_degrees.update(combinations(triple, 2))
    return (matching_size(triples), max(map(matching_size, links.values()), default=0),
            max(pair_degrees.values(), default=0))


def witness(d):
    if d < 2 or d % 2:
        raise ValueError("the tournament order must be odd and at least three")
    indices = range(d + 1)
    design = []
    for i, j, k in combinations(indices, 3):
        for a, b in product(range(2), repeat=2):
            design.append((2*i+a, 2*j+b, 2*k+(a ^ b)))
    for i in indices:
        for offset in range(1, d//2 + 1):
            j = (i + offset) % (d + 1)
            for bit in range(2):
                design.append(tuple(sorted((2*i, 2*i+1, 2*j+bit))))

    triples = list(design)
    design_points = 2 * (d + 1)
    apex = design_points
    for _ in range(d - design_points // 3):
        for start in (apex + 1, apex + d + 2):
            triples.extend((apex, a, b) for a, b in combinations(range(start, start+d+1), 2))
        apex += 2*d + 3
    return design, triples


def five_petal_witness():
    tokens = Path(__file__).with_name("five-petal-block.txt").read_text().split()
    block = [tuple(map(int, token)) for token in tokens]
    for start in (0, 5):
        block.extend((a, b, 10) for a, b in combinations(range(start, start + 5), 2))
    triples = list(block)
    for start in (12, 17):
        triples.extend((11, a, b) for a, b in combinations(range(start, start + 5), 2))
    return block, triples


def ch(d, matching_cap):
    return d * matching_cap + (d // 2) * (matching_cap // ((d + 1) // 2))


def upper_cases(d):
    h, g = ch(d, d), ch(d, d - 1)
    neighborhood = (3*h + 3*g - 1) // 2
    none = d * (neighborhood + 4*d) // 2
    one = min((d*neighborhood + (d-1)*4*d + h) // 2,
              h + (d-1)*(neighborhood+h) // 2)
    two = 2*h + (d-2)*(neighborhood+h) // 2
    return h, g, neighborhood, none, one, two


def verify():
    expected = {
        4: (20, 14, 50, 132, 125, 110),
        5: (27, 22, 73, 232, 227, 204),
        6: (42, 33, 112, 408, 417, 392),
    }
    for d, row in expected.items():
        if upper_cases(d) != row:
            raise ValueError(f"upper case mismatch for D={d}")
        print(f"r={d+1}: upper {max(row[3:])}, case bounds {row[3:]}")

    block, five = five_petal_witness()
    degrees = Counter(pair for triple in block for pair in combinations(triple, 2))
    for a, b in combinations(range(11), 2):
        degree = 4
        if b == a + 5 and a < 5:
            degree = 0
        elif (a, b) == (1, 8):
            degree = 2
        if degrees[a, b] != degree:
            raise ValueError(f"incorrect pair degree at {(a, b)}")
    if len(block) != 66 or len(five) != 86 or core_maxima(five) != (4, 4, 4):
        raise ValueError("incorrect five-petal witness")
    print("r=5: 86 triples, largest petal counts by core size (4, 4, 4)")

    design, triples = witness(6)
    pairs = Counter(p for triple in design for p in combinations(triple, 2))
    if len(design) != 182 or len(pairs) != 91 or set(pairs.values()) != {6}:
        raise ValueError("unbalanced two-design on fourteen points")
    maxima = core_maxima(triples)
    if len(triples) != 266 or len(set().union(*triples)) != 44 or maxima != (6, 6, 6):
        raise ValueError("incorrect seven-petal witness")
    print(f"r=7: {len(triples)} triples, largest petal counts by core size {maxima}")

    # Each planted family triggers exactly one of the three obstructions.
    for size in range(3):
        core = tuple(range(size))
        controls = [core + tuple(range(size+(3-size)*i, size+(3-size)*(i+1)))
                    for i in range(7)]
        failures = [j for j, count in enumerate(core_maxima(controls)) if count > 6]
        if failures != [size]:
            raise ValueError(f"failed to isolate the planted core of size {size}")
    print("Detected each of three planted forbidden core sizes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-witness", type=int, nargs="?", const=7, choices=(5, 7))
    petals = parser.parse_args().emit_witness
    if petals:
        triples = five_petal_witness()[1] if petals == 5 else witness(6)[1]
        for triple in sorted(triples):
            print(*triple)
    else:
        verify()
