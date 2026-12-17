"""Finite angular-family check for sparse six-cycle transition cores."""

from itertools import combinations


COLORS = range(6)
FULL = (1 << 6) - 1
EDGES = {1 << i | 1 << ((i + 1) % 6) for i in COLORS}
PAIRS = {
    1 << i | 1 << j for i, j in combinations(COLORS, 2)
} - EDGES
TRIPLES = {
    sum(1 << i for i in g) for g in combinations(COLORS, 3)
}
TYPES = sorted(PAIRS | TRIPLES)


def eligible(family):
    return (
        any(g in TRIPLES for g in family)
        and all((a | b) != FULL for a, b in combinations(family, 2))
        and all(any(not (a & b) for b in family) for a in family)
    )


def connected_components(graph):
    unseen = set(range(len(graph)))
    while unseen:
        deck = [unseen.pop()]
        for i in deck:
            for j in graph[i] & unseen:
                unseen.remove(j)
                deck.append(j)
        yield set(deck)


def passes(family):
    strict = {
        a for a in family if any((a|b).bit_count() == 5 for b in family)
    }
    neighbours = {a: [b for b in family if not (a & b)] for a in family}

    def word_extensions(prefix):
        if len(prefix) == 6:
            if not (prefix[0] & prefix[-1]):
                yield prefix
        else:
            for a in neighbours[prefix[-1]]:
                yield from word_extensions(prefix + (a,))

    words = [w for a in family for w in word_extensions((a,))]
    ids = {w: i for i, w in enumerate(words)}
    graph = [set() for w in words]
    for i, j in combinations(range(len(words)), 2):
        a, b = words[i], words[j]
        if all(
            a[k] not in strict or a[k] not in (b[(k+1)%6], b[k-1])
            for k in COLORS
        ):
            graph[i].add(j)
            graph[j].add(i)
    return any(
        {value for i in part for value in words[i]} == set(family)
        and all(ids[words[i][1:] + words[i][:1]] in part for i in part)
        for part in connected_components(graph)
    )


def canonical(family):
    copies = []
    for sign in (-1, 1):
        for offset in COLORS:
            copies.append(tuple(sorted(
                sum(1 << ((sign*i + offset) % 6) for i in COLORS if a & (1 << i))
                for a in family
            )))
    return min(copies)


def main():
    expected_counts = [(36,0,0), (216,0,0), (1406,984,936)]
    expected_families = {
        (5,7,18,40), (5,13,18,40), (5,18,19,40),
        (5,18,21,40), (9,11,18,36),
    }
    exceptions = set()
    for size, expected in zip(range(2,5), expected_counts):
        tested = kept = binary = 0
        for family in combinations(TYPES, size):
            if not eligible(family):
                continue
            tested += 1
            if not passes(family):
                continue
            kept += 1
            if any(all(a & pair for a in family)
                   for pair in (1 << i | 1 << j for i,j in combinations(COLORS,2))):
                binary += 1
            else:
                exceptions.add(canonical(family))
        if (tested,kept,binary) != expected:
            raise ValueError(f"Unexpected counts for size {size}: {tested,kept,binary}")
        print(size, tested, kept, binary)
    if exceptions != expected_families:
        raise ValueError(f"Unexpected nonbinary family representatives: {exceptions}")
    for f in exceptions:
        p = [m for m in f if m in PAIRS]
        t = [m for m in f if m in TRIPLES]
        if len(p) != 3 or len(t) != 1 or sum(p) != FULL or (p[0]&p[1]) or (p[0]&p[2]) or (p[1]&p[2]) or not any((m&t[0])==m for m in p):
            raise ValueError(f"Invalid three-pair structure: {f}")
    print("Five nonbinary orbits verified")


if __name__ == "__main__":
    main()
