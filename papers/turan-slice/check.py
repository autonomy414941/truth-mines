"""Finite checks of the combinatorial ingredients in the Turán layer bound.

Only the standard library is needed. Graphs in the exhaustive tests have
at most six vertices. In the larger, constructed examples the witnesses
and obstructions follow directly from the named parts.
"""

from itertools import combinations, product
from random import Random


def choose2(n):
    return n * (n - 1) // 2


def turan(m, r):
    a = m // r
    return choose2(m) - a * m + r * choose2(a + 1)


def defect(x, a):
    return (x - a) * (x - a - 1) // 2


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def partitions(m):
    def gen(prefix, high):
        if len(prefix) == m:
            yield prefix
        else:
            for v in range(high + 2):
                yield from gen(prefix + (v,), max(high, v))
    yield from gen((), -1)


def layer_checks():
    total = negative = low_tests = budgets = 0
    for m in range(2, 7):
        V = range(m)
        pairs = list(combinations(V, 2))
        pos = {e: 1 << i for i, e in enumerate(pairs)}

        def mask(W):
            return sum(pos[e] for e in combinations(sorted(W), 2))

        by_r = [[] for _ in V]
        for part in partitions(m):
            r = max(part) + 1
            if r < m:
                blocks = tuple(frozenset(v for v in V if part[v] == i) for i in range(r))
                by_r[r].append((sum(map(mask, blocks)), blocks))
        clq = {r: [mask(W) for W in combinations(V, r + 1)] for r in range(1, m)}
        for code in range(1 << len(pairs)):
            total += 1
            e = code.bit_count()
            H = [set(V) for _ in V]
            for pair, value in pos.items():
                if value & code:
                    i, j = pair
                    H[i].remove(j)
                    H[j].remove(i)
            for r in range(1, m):
                if any((code & c) == c for c in clq[r]):
                    continue
                negative += 1
                a = m // r
                t = turan(m, r) - e
                internal, parts = min(by_r[r], key=lambda u: (code & u[0]).bit_count())
                p = (code & internal).bit_count()
                q = len(pairs) - e - internal.bit_count() + p
                assert p <= t
                assert q + sum(defect(len(g), a) for g in parts) == t + p
                for group in parts:
                    for v in group:
                        inside = len(group - H[v])
                        assert inside == min(len(g - H[v]) for g in parts)
                        assert inside ** 2 <= q
                        assert len(H[v]) == len(group) - inside + len(H[v] - group)
                for b in range(m + 1):
                    B = {v for v in V if len(H[v]) > a + b}
                    if len(B) > b + 1:
                        continue
                    groups = [g - B for g in parts]
                    if any(mask(g) & code for g in groups):
                        continue
                    low_tests += 1
                    Q = sum(len(H[v] - B - g) for g in groups for v in g) // 2
                    assert Q <= q
                    for size in range(1, len(B) + 1):
                        for S in combinations(B, size):
                            if (mask(S) & code) != mask(S):
                                continue
                            common = [len(g.difference(*(H[v] for v in S))) for g in groups]
                            for cut in range(1, max(common) + 2):
                                poor = [u for u in common if u < cut]
                                assert Q + (len(poor) - size) * a <= t + sum(poor)
                                budgets += 1
                    if not B:
                        break
    return total, negative, low_tests, budgets


def shadow_checks():
    """One-defect examples. The two graphs have identical edge counts."""
    cases = 0
    for j in range(2, 8):
        for r in range(j, j + 3):
            for a in (3, 5, 16, 33):
                z = r * a
                m = z + 1
                ordinary = {i: set(range(a * i, a * (i + 1))) for i in range(r)}
                marked = {i: {a * i} if i < j else ordinary[i] for i in ordinary}
                full = {(u, v) for u, v in combinations(range(z), 2) if u // a != v // a}
                full.update((v, z) for g in marked.values() for v in g)
                bad = full - {(0, a)}
                yes = full - {(1, a + 1)}
                assert len(yes) == len(bad)
                t = turan(m, r) - len(bad)
                assert t == (j - 1) * (a - 1)
                # On the negative input every transversal is blocked.
                assert marked[0] == {0} and marked[1] == {a}
                assert (0, a) not in bad
                cycle = (z, 0, a + 1, 1, a)
                assert all(edge(cycle[i - 1], cycle[i]) in bad for i in range(5))
                rest = list(range(2 * a, z, a))
                assert all(e in bad for e in combinations(rest, 2))
                assert all(edge(c, v) in bad for c in cycle for v in rest)
                assert all(e in yes for e in combinations(range(0, z + 1, a), 2))
                # Q = 1, D = j, s = 1, U = j. Equality is attained.
                assert 1 + (j - 1) * a == t + j
                cases += 1
    return cases


def selection_checks():
    """Exhaust all conflicts, using bit masks for groups and vertices."""
    shapes = [(2, 2, 1), (1, 2, 2, 1), (2, 1, 1, 1, 1), (1,) * 6]
    checked = high = easy = 0
    for shape in shapes:
        n = sum(shape)
        cls = [i for i, s in enumerate(shape) for _ in range(s)]
        V = list(range(n))
        groups = [sum(1 << v for v in V if cls[v] == i) for i in range(len(shape))]
        pairs = [(v, w) for v, w in combinations(V, 2) if cls[v] != cls[w]]
        for state in range(1 << len(pairs)):
            ban = [groups[cls[v]] for v in V]
            for j, (v, w) in enumerate(pairs):
                if state >> j & 1:
                    ban[v] |= 1 << w
                    ban[w] |= 1 << v
            full = (1 << n) - 1
            # Independent enumerator of subset sizes feasible in any mask.
            best = [0] * (1 << n)
            for A in range(1, 1 << n):
                bit = A & -A
                v = bit.bit_length() - 1
                best[A] = max(best[A ^ bit], 1 + best[A & ~ban[v]])
            for p in range(3, min(5, len(shape)) + 1):
                # Try every nonempty choice of the distinguished group.
                for W in groups:
                    heavy = [v for v in V if not W >> v & 1
                             and (p - 1) * (ban[v] & W).bit_count() >= W.bit_count()]
                    assert len(heavy) * W.bit_count() <= (p - 1) * state.bit_count()
                    light = full & ~W & ~sum(1 << v for v in heavy)
                    simple = best[light] >= p - 1
                    hard = any(best[full & ~ban[v]] >= p - 1 for v in heavy)
                    assert (simple or hard) == (best[full] >= p)
                    checked += 1
                    high += hard and not simple
                    easy += simple and not hard
    assert min(high, easy) > 0
    return checked, high, easy


def merge_frequency(values, K):
    """Parallel weighted summaries. At most K keys survive any merge."""
    stage = [{v: 1} for v in values]
    if not stage:
        return {}
    while len(stage) > 1:
        after = []
        for i in range(0, len(stage), 2):
            cell = stage[i].copy()
            if i + 1 < len(stage):
                for k, c in stage[i + 1].items():
                    cell[k] = cell.get(k, 0) + c
            while len(cell) > K:
                keys = list(cell)[:K + 1]
                q = min(cell[k] for k in keys)
                for k in keys:
                    cell[k] -= q
                    if not cell[k]:
                        del cell[k]
            after.append(cell)
        stage = after
    return stage[0]


def label_checks():
    rng = Random(935217)
    for K in (1, 2, 4, 7, 16, 31):
        for i in range(1, 201):
            a = [rng.randrange(1 + 3 * K) for _ in range(4 * i)]
            y = merge_frequency(a, K)
            assert len(y) <= K
            counts = [0] * (1 + 3 * K)
            for v in a:
                counts[v] += 1
            for j, c in enumerate(counts):
                assert 0 <= (c - y.get(j, 0)) * (K + 1) <= len(a)
    # Stress the gap between raw row minima and true class minima.
    # The following uses J = 32 on examples satisfying the frequency
    # inequalities directly, without astronomical asymptotic thresholds.
    trials = failures = 0
    for r, s in ((2, 48), (4, 57), (8, 72)):
        n = r * s
        for _ in range(18):
            labels = list(range(n))
            rng.shuffle(labels)
            groups = [set(labels[k:k + s]) for k in range(0, n, s)]
            own = {x: g for g in groups for x in g}
            H = [own[v].copy() for v in range(n)]
            for _ in range(3 * s):
                i, j = rng.sample(range(n), 2)
                if len(H[i]) < s + s // 8 and len(H[j]) < s + s // 8:
                    H[i].add(j)
                    H[j].add(i)
            lists = [sorted(row)[:32] for row in H]
            for v in range(n):
                counts = {}
                for j in H[v]:
                    for tag in lists[j]:
                        counts[tag] = counts.get(tag, 0) + 1
                first = min(own[v])
                failures += min(H[v]) != first
                assert 2 * (counts[first] - s // 16) >= s
                assert all(2 * val < s for tag, val in counts.items() if tag not in own[v])
                estimate = min(tag for tag, val in counts.items()
                               if 2 * (val - rng.randrange(s // 16 + 1)) >= s)
                assert estimate == first
                trials += 1
    assert failures > 0
    return 1200, trials, failures


if __name__ == "__main__":
    print("graphs, negative pairs, partitions, budget tests", layer_checks())
    print("paired obstructions", shadow_checks())
    print("branches, heavy-only, light-only", selection_checks())
    print("summaries, decoded rows, raw minimum errors", label_checks())
