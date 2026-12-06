"""Construct and check block-list colorings, using exact integer operations."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from math import gcd


def require(value, message):
    if not value:
        raise ValueError(message)


def bipartite_ranks(edges, degree):
    """Color bipartite multiedges by alternating two ranks at a time."""
    colors = []
    incident = defaultdict(dict)
    for i, (u, v) in enumerate(edges):
        x, y = (0, u), (1, v)
        a = next(k for k in range(degree) if k not in incident[x])
        b = next(k for k in range(degree) if k not in incident[y])
        if a != b and b in incident[x]:
            walk = []
            cur, hue = x, b
            while hue in incident[cur]:
                j = incident[cur][hue]
                walk.append((cur, hue, j))
                l, r = edges[j]
                cur = (1, r) if cur[0] == 0 else (0, l)
                hue = a + b - hue
            require(cur != y, "alternating path parity")
            for _, old, j in walk:
                l, r = edges[j]
                del incident[0, l][old], incident[1, r][old]
            for _, old, j in walk:
                l, r = edges[j]
                new = a + b - old
                colors[j] = new
                incident[0, l][new] = incident[1, r][new] = j
        incident[x][b] = incident[y][b] = i
        colors.append(b)
    return colors


def list_color(edges, lists, degree):
    ranks = bipartite_ranks(edges, degree)
    hues = [None] * len(edges)
    for hue in sorted(set().union(*lists)):
        choices = defaultdict(list)
        for i, ((left, _), allowed) in enumerate(zip(edges, lists)):
            if hues[i] is None and hue in allowed:
                choices[left].append(i)
        for options in choices.values():
            options.sort(key=ranks.__getitem__, reverse=True)
        free = deque(choices)
        accepted = {}
        while free:
            left = free.popleft()
            if not choices[left]:
                continue
            i = choices[left].pop()
            right = edges[i][1]
            old = accepted.get(right)
            if old is None or ranks[old] < ranks[i]:
                accepted[right] = i
                if old is not None:
                    free.append(edges[old][0])
            else:
                free.append(left)
        for i in accepted.values():
            hues[i] = hue
    require(None not in hues, "uncolored slot edge")
    return hues


def euler(n, edges):
    neighbors = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        neighbors[u].append((i, v))
        neighbors[v].append((i, u))
    used = set()
    stack, tour = [edges[0][0]], []
    while stack:
        u = stack[-1]
        if not neighbors[u]:
            tour.append(stack.pop())
            continue
        i, v = neighbors[u].pop()
        if i not in used:
            used.add(i)
            stack.append(v)
    require(len(tour) == len(edges) + 1 and tour[0] == tour[-1], "Euler circuit")
    return list(zip(tour, tour[1:]))


def regular_arcs(n, edges, t, r):
    g = gcd(r, 2)
    require(n % 2 == 0 and t % 2 and t * g >= r, "odd threshold")
    if r % 2:
        augmented = edges + [(v, n) for v in range(n)]
        oriented = [(u, v) for u, v in euler(n + 1, augmented) if n not in (u, v)]
        correcting = set()
    else:
        tour = euler(n, edges)
        correcting = set(tour)
        oriented, seen, reverse = [], set(), False
        for u, v in tour:
            if u not in seen:
                seen.add(u)
                reverse = not reverse
            oriented.append((v, u) if reverse else (u, v))
    forward_twice = t * t + t * (r // g)
    for u, v in oriented:
        numerator = forward_twice
        if numerator % 2:
            numerator += 1 if (u, v) in correcting else -1
        forward = numerator // 2
        require(0 <= forward <= t * t, "nonnegative integral split")
        yield from [(u, v)] * forward
        yield from [(v, u)] * (t * t - forward)


def slots(edges, sizes, degree):
    if all(b % 2 == 0 for b in sizes):
        for u, v in edges:
            for x, y in ((u, v), (v, u)):
                for i, j in product(range(sizes[x] // 2), range(sizes[y] // 2)):
                    yield (x, i), (y, j)
                    yield (x, i), (y, j)
        return
    require(len(set(sizes)) == 1, "odd multiplicities must be uniform")
    t = sizes[0]
    left, right = Counter(), Counter()
    for u, v in regular_arcs(len(sizes), edges, t, degree // t):
        yield (u, left[u] // degree), (v, right[v] // degree)
        left[u] += 1
        right[v] += 1
    for v in range(len(sizes)):
        require(left[v] % degree == right[v] % degree == 0, "slot capacity")
        require((left[v] + right[v]) // degree == t, "owner slot count")


def detach(owner_pairs, hues, sizes):
    # The two entries carry current endpoints, independent of slot orientation.
    ends = [[(u, -1), (v, -1)] for u, v in owner_pairs]
    for v, b in enumerate(sizes):
        bins = defaultdict(list)
        for i, (x, y) in enumerate(ends):
            if x[0] == v:
                bins[y].append((i, 0))
            if y[0] == v:
                bins[x].append((i, 1))
        links, records = [], []
        for neighbor, items in bins.items():
            require(len(items) % b == 0, "neighbor quota")
            for j, (i, side) in enumerate(items):
                links.append(((neighbor, j // b), hues[i]))
                records.append((i, side))
        for (i, side), clone in zip(records, bipartite_ranks(links, b)):
            ends[i][side] = (v, clone)
    return [(tuple(sorted(pair)), h) for pair, h in zip(ends, hues)]


def validate(edges, sizes, lists, colored, vertex_colors=None):
    expected = {((u, i), (v, j)) for u, v in edges
                for i, j in product(range(sizes[u]), range(sizes[v]))}
    degrees = Counter(x for pair in expected for x in pair)
    degree = max(degrees.values(), default=0)
    require(all(len(lists[e]) >= degree for e in edges), "block-list size")
    used = defaultdict(set)
    if vertex_colors is not None:
        palette = range(degree + 2)
        require(len(vertex_colors) == len(sizes) and all(c in palette for c in vertex_colors),
                "vertex palette")
        require(all(set(lists[e]).issubset(palette) for e in edges), "total edge palette")
        require(all(vertex_colors[u] != vertex_colors[v] for u, v in edges),
                "adjacent vertex colors")
    for (x, y), h in colored:
        require((x, y) in expected, "missing or duplicate pair")
        expected.remove((x, y))
        require(h in lists[x[0], y[0]], "block-list membership")
        for end in (x, y):
            require(h not in used[end], "incident color collision")
            used[end].add(h)
            if vertex_colors is not None:
                require(h != vertex_colors[end[0]], "endpoint color")
    require(not expected, "incomplete coloring")


def demonstrate(edges, sizes, mode):
    n = len(sizes)
    degree = [0] * n
    for u, v in edges:
        degree[u] += sizes[v]
        degree[v] += sizes[u]
    D = max(degree, default=0)
    vertex_colors = None
    if mode == "precolored":
        vertex_colors = []
        for v in range(n):
            forbidden = {vertex_colors[u] for u, w in edges if w == v}
            vertex_colors.append(next((v + j) % (D + 2) for j in range(D + 2)
                                      if (v + j) % (D + 2) not in forbidden))
        lists = {(u, v): set(range(D + 2)) - {vertex_colors[u], vertex_colors[v]}
                 for u, v in edges}
    elif mode == "varied":
        lists = {e: {(k + j) % (D + 3) for k in range(D)}
                 for j, e in enumerate(edges)}
    else:
        lists = {e: set(range(D)) for e in edges}
    model = list(slots(edges, sizes, D))
    pairs = [tuple(sorted((x[0], y[0]))) for x, y in model]
    hues = list_color(model, [lists[p] for p in pairs], D)
    result = detach(pairs, hues, sizes)
    validate(edges, sizes, lists, result, vertex_colors)
    return lists, result


def main():
    count = 0
    options = list(combinations(range(4), 2))
    for mask in range(1 << len(options)):
        edges = [edge for i, edge in enumerate(options) if mask >> i & 1]
        for mode in ("precolored", "varied"):
            for sizes in ([2] * 4, [2, 4, 2, 6]):
                demonstrate(edges, sizes, mode)
                count += 1
    # Use complete graphs and complete graphs with a perfect matching removed.
    for n, r, t in [(2, 1, 1), (4, 2, 1), (4, 3, 3), (6, 4, 3),
                    (6, 5, 5), (8, 6, 3), (10, 8, 5)]:
        edges = [(u, v) for u, v in combinations(range(n), 2)
                 if r == n - 1 or (u // 2 != v // 2)]
        for mode in ("precolored", "varied", "common"):
            demonstrate(edges, [t] * n, mode)
            count += 1
    petersen = sorted({tuple(sorted(edge)) for i in range(5)
                       for edge in [(i, (i + 1) % 5), (i, i + 5),
                                    (i + 5, 5 + (i + 2) % 5)]})
    demonstrate(petersen, [3] * 10, "varied")
    count += 1
    # Three disjoint copies of K4 with one edge subdivided attach to vertex 0.
    # A perfect matching in the base would have to cover all three bridges.
    bridges, lobes = [], []
    for first in (1, 6, 11):
        a, b, c, d, midpoint = range(first, first + 5)
        bridges.append((0, midpoint))
        lobes.extend(e for e in combinations((a, b, c, d), 2) if e != (a, b))
        lobes.extend(((a, midpoint), (b, midpoint)))
    base = sorted(bridges + lobes)
    degrees = Counter(v for e in base for v in e)
    require(degrees == dict.fromkeys(range(16), 3), "cubic three-bridge base")
    _, factorization = demonstrate(base, [3] * 16, "common")
    require(Counter(h for _, h in factorization) == dict.fromkeys(range(9), 24),
            "nine perfect matchings in the triple blowup")
    count += 1
    edges, sizes = [(0, 1)], [2, 2]
    lists, result = demonstrate(edges, sizes, "common")
    count += 1
    pair, hue = result[0]
    negatives = [result[:-1], result + [result[0]],
                 [(pair, -1)] + result[1:],
                 [(p, hue) for p, _ in result]]
    for bad in negatives:
        try:
            validate(edges, sizes, lists, bad)
        except ValueError:
            continue
        raise RuntimeError("corrupt coloring accepted")
    print(f"{count} constructive instances passed; {len(negatives)} corruptions rejected")


if __name__ == "__main__":
    main()
