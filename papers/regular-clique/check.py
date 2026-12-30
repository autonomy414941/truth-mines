"""Finite checks for the signed graph projections.

Uses only the standard library. All clique enumeration here is on tiny,
explicit examples. The analytic lower bound does not rely on this file.
"""

from itertools import combinations, product


def edge(i, j):
    assert i != j
    return (i, j) if i < j else (j, i)


def pairs(n):
    return list(combinations(range(n), 2))


def profile(n, E):
    d = [0] * n
    for i, j in E:
        assert 0 <= i < j < n
        d[i] += 1
        d[j] += 1
    return d


def cliques(n, E, k):
    return [s for s in combinations(range(n), k)
            if all(p in E for p in combinations(s, 2))]


def lift(n, E):
    """Order the endpoints by label and plant the extra edge (n,n+1)."""
    m = n + 2
    F = set()
    for i, j in product(range(m), repeat=2):
        b = i + m
        c = j + 2 * m
        d = i + 3 * m
        F.add((j + m, d))
        F.add((c, d))
        if (i, j) in E or (i, j) == (n, n + 1):
            F.update(((i, j), (b, c)))
        else:
            F.update(((j, b), (i, c)))
    assert profile(4 * m, F) == [2 * m] * (4 * m)
    return 4 * m, F


def rectangle(a, b, p, h, x):
    """Use rows from two copies and one common list column."""
    rows = list(product(range(2), range(a), range(p)))
    cols = list(product(range(h), range(b), range(2)))
    tags = rows + cols
    r = len(rows)
    E = set()
    for i, j in pairs(len(tags)):
        u, v, w = tags[i]
        U, V, W = tags[j]
        if j < r:
            keep = u != U and v == V and w != W
        elif i >= r:
            keep = u != U and v == V
        else:
            keep = x[v, V, w, U] == W
        if keep:
            E.add((i, j))
    return len(tags), E


def compare_rectangles():
    count = 0
    for a, b, p, h in [(1, 1, 2, 1), (1, 2, 3, 2),
                        (2, 1, 3, 2), (2, 2, 2, 1), (1, 1, 4, 2)]:
        keys = list(product(range(a), range(b), range(p), range(h)))
        zero = dict.fromkeys(keys, 0)
        n, base = rectangle(a, b, p, h, zero)
        assert n == 2 * a * p + 2 * b * h
        support = set()
        for k in keys:
            diff = base ^ rectangle(a, b, p, h, {**zero, k: 1})[1]
            assert len(diff) == 4
            assert not support & diff
            support |= diff
        for state in product(range(2), repeat=len(keys)):
            x = dict(zip(keys, state))
            _, E = rectangle(a, b, p, h, x)
            ref = sum(all(x[i, j, u, e] == x[i, j, v, e] for e in range(h))
                      for i, j in product(range(a), range(b))
                      for u, v in pairs(p))
            assert len(cliques(n, E, h + 2)) == 2 * ref
            assert len(E) == len(base)
            count += 1
    return count


def compare_lifts():
    tests = 0
    for n in range(0, 6):
        edge_list = pairs(n)
        size, empty = lift(n, set())
        support = set()
        for e in edge_list:
            diff = empty ^ lift(n, {e})[1]
            assert len(diff) == 4
            assert not support & diff
            support |= diff
        for mask in range(2 ** len(edge_list)):
            E = {e for k, e in enumerate(edge_list) if mask >> k & 1}
            size, F = lift(n, E)
            m = size // 4
            for k in range(3, n + 2):
                found = cliques(n, E, k)
                # A clique of size at least five must contain a base
                # vertex, excludes layer D and uses at most two B,C.
                # Check its possible extension and also enumerate the
                # entire lift on the smallest graphs.
                if n <= 3 or n == 4 and k == 3:
                    assert bool(found) == bool(cliques(size, F, k + 2))
                for S in found:
                    extended = S + (n + m, n + 1 + 2 * m)
                    assert all(p in F for p in combinations(extended, 2))
                for r in range(k, m + 1):
                    for A in cliques(m, F, r):
                        assert set(A) <= set(range(n))
                        assert all(e in E for e in combinations(A, 2))
            tests += 1
    # A lift of a graph with zero vertices does contain a triangle.
    # The disjoint planted edge cannot be ignored at every threshold.
    size, F = lift(0, set())
    assert cliques(size, F, 3) and not cliques(size, F, 4)
    # The tempting simpler two-copy lift admits false positives.
    E = {(0, 1), (2, 3)}
    bad = {(i, j) for i, j in pairs(8)
           if ((i // 4 == j // 4) == ((min(i % 4, j % 4),
                                        max(i % 4, j % 4)) in E))}
    assert profile(8, bad) == [4] * 8 and not cliques(4, E, 3)
    assert (0, 1, 6, 7) in cliques(8, bad, 4)
    return tests


def circular_graph(n, e):
    """Use long offsets and one long Hamilton cycle for the remainder."""
    assert n >= 7
    t, r = divmod(e, n)
    j = (n - 1) // 2 if n % 2 else n // 2 - 1 - (n % 4 == 2)
    cycle = [(i * j) % n for i in range(n)]
    assert len(set(cycle)) == n
    offsets = [d for d in range((n - 1) // 2, 0, -1) if d != j]
    assert t <= len(offsets)
    E = {edge(i, (i + d) % n) for d in offsets[:t] for i in range(n)}
    if 2 * r <= n:
        positions = range(0, 2 * r, 2)
    else:
        positions = set(range(n)) - set(range(0, 2 * (n - r), 2))
    E.update(edge(cycle[i], cycle[(i + 1) % n]) for i in positions)
    assert len(E) == e
    d = profile(n, E)
    assert max(d) - min(d) <= 1
    gap = min([j] + offsets[:t])
    assert all(min(v - u, u + n - v) >= gap for u, v in E)
    return E, gap


def complete_order(m, d, b, E, l):
    """Regular completion. Vertices start with the anchors, then the core."""
    assert m * d % 2 == 0 and profile(b, E) == [b // 2] * b
    u = l + b
    x = m - u
    r, s = d - u + 1, d - l - b // 2
    assert 0 <= r <= x and 0 <= s <= x
    base = {(a + l, z + l) for a, z in E}
    F = base | {(i, j) for i in range(l) for j in range(i + 1, u)}
    cross = [0] * x
    p = 0
    for i in range(u):
        for _ in range(r if i < l else s):
            F.add((i, u + p % x))
            cross[p % x] += 1
            p += 1
    residual = x * d - p
    assert residual >= 0 and residual % 2 == 0
    H, gap = circular_graph(x, residual // 2)
    hdeg = profile(x, H)
    order = sorted(range(x), key=cross.__getitem__)
    placed = [None] * x
    for i, j in zip(sorted(range(x), key=hdeg.__getitem__, reverse=True), order):
        assert hdeg[i] + cross[j] == d
        placed[i] = u + j
    F.update(edge(placed[i], placed[j]) for i, j in H)
    assert profile(m, F) == [d] * m
    assert {(i, j) for i, j in F if l <= i and j < u} == base
    assert all((i, j) in F for i in range(l) for j in range(i + 1, u))
    omissions = min(l - sum((a, j) in F for a in range(l))
                    for j in range(u, m))
    assert omissions == l * (x - r) // x
    return omissions, x // gap, F - base


def compare_completions():
    types = set()
    count = 0
    for m in range(168, 180):
        for d in (m // 3, m // 2, 2 * m // 3, 3 * m // 4):
            d -= (m * d) % 2
            for l in (31, 35):
                fixed = []
                for E in (set(), {(0, 1), (0, 2), (1, 2)}):
                    b, B = lift(3, E)
                    miss, cap, extras = complete_order(m, d, b, B, l)
                    assert cap <= miss
                    fixed.append(extras)
                assert fixed[0] == fixed[1]
                types.add((m - b - l) % 4)
                count += 1
    # A finite case where the sufficient gap test has insufficient slack.
    assert complete_order(171, 128, *lift(3, set()), 25)[:2] == (8, 9)
    assert len(types) == 4
    return count


if __name__ == "__main__":
    print("rectangular input tables", compare_rectangles())
    print("graphs through five vertices", compare_lifts())
    print("paired degree completions", compare_completions())
