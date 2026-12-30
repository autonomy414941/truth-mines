"""Exact small cases for the deletion, order, and regrouping arguments."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import prod


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask


def pairs(n):
    return [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]


def widths(n, edges):
    """For each subset, include its external boundary in the width."""
    cuts = [sum(0 < e & u < e for e in edges) for u in range(1 << n)]
    carve = cuts[:]
    order = cuts[:]
    for u in range(1, 1 << n):
        if u.bit_count() > 1:
            branch = min(max(carve[x], carve[u ^ x]) for x in subsets(u) if x < (u ^ x))
            carve[u] = max(cuts[u], branch)
            order[u] = max(cuts[u], min(order[u ^ (1 << i)] for i in range(n) if u >> i & 1))
    return cuts, carve, order


@cache
def blocks(mask, size=0):
    if not mask:
        return ((),)
    return tuple((x,) + y for x in subsets(mask) if x & (mask & -mask)
                 and (not size or x.bit_count() == size)
                 for y in blocks(mask ^ x, size))


def deletion():
    _, path_carving, path_order = widths(3, (3, 6))
    assert (path_carving[-1], path_order[-1]) == (2, 1)
    count = 0
    for n, max_mult in ((5, 1), (4, 2)):
        full = (1 << n) - 1
        edge_list = pairs(n)

        @cache
        def solve(edges):
            return widths(n, edges)

        for mult in product(range(max_mult + 1), repeat=len(edge_list)):
            edges = tuple(e for e, r in zip(edge_list, mult) for _ in range(r))
            cuts, carve, order = solve(edges)
            delta = max(cuts[1 << i] for i in range(n))
            # A prefix layout does not test every singleton by itself.
            assert delta <= carve[-1] <= max(delta, order[-1])
            assert delta <= 2 * order[-1]
            for parts in blocks(full):
                for k in range(1, 4):
                    bad = [s for s in parts if carve[s] > k]
                    kept = tuple(e for e in edges if any((s & e) == e and s not in bad
                                                          for s in parts))
                    cap = max(s.bit_count() for s in parts)
                    assert len(edges) - len(kept) <= k * len(parts) + delta * cap * len(bad)
                    assert solve(kept)[1][-1] <= k
                    count += 1
        solve.cache_clear()
    return count


@cache
def layouts(mask):
    if mask.bit_count() == 1:
        return (mask,)
    # Unordered full binary trees with distinct named leaves.
    return tuple((x, y) for a in subsets(mask) if a < (mask ^ a)
                 for x in layouts(a) for y in layouts(mask ^ a))


def flatten(tree):
    parent, descendants, leaf = {}, {}, {}

    def visit(node, pred):
        i = len(parent)
        parent[i] = pred
        if isinstance(node, int):
            leaf[i] = node
            descendants[i] = {i}
        else:
            x = visit(node[0], i)
            y = visit(node[1], i)
            descendants[i] = {i} | descendants[x] | descendants[y]
        return i

    visit(tree, None)
    return parent, descendants, leaf


def cluster(parent, k):
    parts = [{v} for v in parent]
    while True:
        owner = {v: j for j, part in enumerate(parts) for v in part}
        edges = [(owner[v], owner[p]) for v, p in parent.items()
                 if p is not None and owner[p] != owner[v]]
        deg = Counter(a for e in edges for a in e)
        assert len(edges) == len(parts) - 1 and max(deg.values(), default=0) <= 3
        for i, j in edges:
            if len(parts[i]) + len(parts[j]) <= k and deg[i] + deg[j] <= 5:
                parts[i] |= parts[j]
                parts.pop(j)
                break
        else:
            return parts


def trees():
    count = 0
    for tree in layouts(63):
        parent, desc, leaf = flatten(tree)
        ordered = list(leaf)
        for k in range(1, 12):
            parts = cluster(parent, k)
            assert k * len(parts) <= 16 * len(parent)
            assert sum(len(g) for g in parts) == len(parent)
            for part in parts:
                assert len(part) <= k
                assert sum(parent[v] not in part for v in part) == 1
                for v in part:
                    piece = part & desc[v]
                    assert sum((a in piece) != (b in piece)
                               for a, b in parent.items() if b is not None) <= 4
            count += 1
        # Test the retraction used when a small minority of leaves remain.
        for chosen in subsets(63):
            active = {v for v in leaf if chosen & leaf[v]}
            assigned = {}
            for v in ordered:
                j = v
                while not (active & desc[j]):
                    j = parent[j]
                assigned[v] = next(x for x in ordered if x in active & desc[j])
            for sub in desc.values():
                sites = {assigned[v] for v in sub & leaf.keys()}
                if sub & active:
                    assert sites == sub & active
                else:
                    assert len(sites) == 1
    return count


def ports():
    # Uniform support on four binary ports. If C is the product of fiber
    # sizes raised to their own sizes, H = log(n) - log(C)/n.
    count = 0
    for support in range(1, 1 << 16):
        words = [x for x in range(16) if support >> x & 1]
        costs = {}
        for mask in range(16):
            c = Counter(x & mask for x in words)
            costs[mask] = prod(r ** r for r in c.values())
        for i, j in product((1, 2), (4, 8)):
            # The two possible absolute-height orders (3,1) and (1,3).
            scores = []
            for x, y in ((i, j), (j, i)):
                last = x ^ (3 if x <= 2 else 12)
                masks = (0, x, x | y, 15 ^ last, 15)
                a = b = 1
                for t, g in enumerate((3, 1, -1, -3)):
                    u, v = costs[masks[t]], costs[masks[t + 1]]
                    if g < 0:
                        u, v = v, u
                    a *= u ** abs(g)
                    b *= v ** abs(g)
                scores.append((a, b))
            # Total lower bound for the two orders is 4*(2H_A-H_all).
            assert (prod(a for a, _ in scores) * costs[i | j] ** 8 >=
                    prod(b for _, b in scores) * (costs[0] * costs[15]) ** 4)
            count += 1
    return count


def sector():
    # A pair of distinct partitions gives a nontrivial balanced boundary.
    ps = blocks(255, 4)
    assert len(ps) == 35
    pair_edges = pairs(8)
    edges = {p: [e for e in pair_edges if any((e & s) == e for s in p)] for p in ps}
    count = 0
    for p, r in product(ps, repeat=2):
        es = edges[p] + edges[r]
        assert len(es) == 24
        assert all(sum(bool(e & 1 << i) for e in es) == 6 for i in range(8))
        cut = min(sum(0 < e & u < e for e in es) for u in range(256)
                  if 2 <= u.bit_count() <= 6)
        assert (cut == 0) == (p == r)
        count += 1

    # Use four-position groups, two tags and binary symbols.
    def sector_words(j):
        for labels in product((0, 1), repeat=2):
            yield tuple((j, labels[next(t for t, s in enumerate(ps[j]) if s >> i & 1)])
                        for i in range(8))

    words = [x for j in range(2) for x in sector_words(j)]
    square = {tuple(zip(x, y)) for x, y in product(words, repeat=2)}
    same = {z for z in square if z[0][0][0] == z[0][1][0]}
    assert len(square) == 64 and len(same) == 32

    # Check that six binary registers give bijective port labels for
    # a four-way equality. A generic linear image may be needed with errors.
    local_pairs = list(combinations(range(4), 2))
    images = set()
    for x in range(64):
        y = tuple(tuple(x >> i & 1 for i, e in enumerate(local_pairs) if v in e)
                  for v in range(4))
        images.add(y)
        for i, (a, b) in enumerate(local_pairs):
            assert y[a][sum(a in e for e in local_pairs[:i])] == x >> i & 1
            assert y[b][sum(b in e for e in local_pairs[:i])] == x >> i & 1
    assert len(images) == 64
    # Check the entropy margin estimate using integer arithmetic.
    # H(1/4) - 1/2 - 2H(1/128) > 17/100.
    assert (4 ** 4) ** 800 * (127 ** 127) ** 50 > (
        (3 ** 3) ** 800 * 2 ** (67 * 32) * (128 ** 128) ** 50)
    return count


def expansion():
    """A small ring-valued circuit versus the split-tree expansion."""
    # Coefficients in F_p[z]/(z^3), represented as triples.
    total = 0
    for p in (2, 3, 5, 7):
        zero = (0, 0, 0)

        def add(a, b):
            return tuple((x + y) % p for x, y in zip(a, b))

        def mul(a, b):
            return tuple(sum(a[i] * b[k - i] for i in range(k + 1)) % p for k in range(3))

        def plus(values):
            a = zero
            for v in values:
                a = add(a, v)
            return a

        # Affine inputs followed by two reuses and empty-coefficient paths.
        gates = [None] * 4 + [("*", 0, 1), ("+", 4, 2), ("*", 5, 5),
                              ("*", 6, 3), ("+", 7, 6), ("*", 8, 8)]
        for x in product((0, 1), repeat=4):
            table = []
            walk = []
            for v, op in enumerate(gates):
                if op is None:
                    values = [zero] * 16
                    values[0] = ((v + 1) % p, (v % 2 + 1) % p, 0)
                    for i in range(4):
                        values[1 << i] = ((v * i + x[i] + (v == i)) % p, 0, 0)
                    table.append(values)
                    walk.append({})
                    continue
                kind, i, j = op
                a, b = table[i], table[j]
                if kind == "+":
                    values = [add(u, w) for u, w in zip(a, b)]
                    paths = {r: add(walk[i].get(r, zero), walk[j].get(r, zero))
                             for r in range(v)}
                else:
                    values = [plus(mul(a[l], b[l ^ s]) for l in [0, *subsets(s)])
                              for s in range(16)]
                    paths = {r: add(mul(walk[i].get(r, zero), b[0]),
                                    mul(walk[j].get(r, zero), a[0])) for r in range(v)}
                    paths[v] = (1, 0, 0)
                table.append(values)
                walk.append(paths)

            @cache
            def split(v, s):
                if s.bit_count() == 1:
                    return table[v][s]
                return plus(mul(wt, mul(split(gates[r][1], l), split(gates[r][2], s ^ l)))
                            for r, wt in walk[v].items() if wt != zero
                            for l in subsets(s) if l != s)

            for v in range(len(gates)):
                for mask in range(1, 16):
                    assert split(v, mask) == table[v][mask]
                    total += 1
    return total


def rank_check():
    """All four-by-four binary matrices, and every simple four-vertex hypergraph."""
    count = 0
    for mask in range(1 << 16):
        diag = sum((mask >> (5 * j)) & 1 for j in range(4))
        bad = mask.bit_count() - diag
        # Binary rank by pivot basis.
        rows = {}
        for i in range(4):
            row = (mask >> (4 * i)) & 15
            while row:
                k = row.bit_length()
                if k not in rows:
                    rows[k] = row
                    break
                row ^= rows[k]
        assert len(rows) * (diag + 2 * bad) >= diag ** 2
        count += 1
    hypers = [e for e in range(16) if e.bit_count() >= 2]
    for mask in range(1 << len(hypers)):
        hyper = [e for i, e in enumerate(hypers) if mask >> i & 1]
        for high in range(16):
            touching = sum(bool(e & high) for e in hyper)
            crossings = sum(0 < e & u < e for u in subsets(high) for e in hyper)
            assert 2 * crossings >= (1 << high.bit_count()) * touching
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("These tests require assertions")
    for test in (deletion, trees, ports, sector, expansion, rank_check):
        print(test.__name__, test())
