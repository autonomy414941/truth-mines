"""Exact finite tests for coloured cut resolution. No external dependencies."""
from collections import Counter, defaultdict
from itertools import combinations
from random import Random


def graph(n, edges):
    """First-fit decomposition into matchings, also for parallel edges."""
    s = []
    for u, v in edges:
        assert 0 <= u < v < n
        for g in s:
            if g[u] == u and g[v] == v:
                break
        else:
            g = list(range(n))
            s.append(g)
        g[u], g[v] = v, u
    assert all(g[g[x]] == x for g in s for x in range(n))
    return tuple(tuple(g) for g in s)


def ball(s, r, x):
    active = {x}
    for _ in range(r):
        active = active.union({g[y] for g in s for y in active})
    return active


def base_colour(n, s, radius):
    out = {}
    for u in range(n):
        used = {out[v] for v in ball(s, 2*radius, u) if v in out}
        out[u] = min(set(range(len(used)+1)) - used)
    for root in range(n):
        visible = ball(s, radius, root)
        assert len({out[v] for v in visible}) == len(visible)
    return tuple(out[i] for i in range(n))


def refine(s, chi, r):
    tau = chi
    for _ in range(r):
        records = [(c, tuple(tau[g[v]] for g in s)) for v, c in enumerate(tau)]
        tab = {t: i for i, t in enumerate(sorted(set(records)))}
        tau = tuple(tab[t] for t in records)
    return tau


def cut(s, A):
    return sum(g[x] not in A for g in s for x in A)


def discrepancy(s, tau, U):
    total = 0
    for g in s:
        traffic = Counter((tau[u], tau[g[u]]) for u in U)
        total += sum(max(0, t-traffic[b, a]) for (a, b), t in traffic.items())
    return total


def resolve(s, tau, U, r, m=None):
    """Return the mass layers. With m, allow a thin deleted frontier."""
    index = defaultdict(list)
    for u in sorted(U):
        for i, g in enumerate(s):
            index[i, tau[u], tau[g[u]]].append(u)
    adj = {u: [(i, v) for i, g in enumerate(s)
               for v in index[i, tau[g[u]], tau[u]]] for u in U}
    left = set(U)
    f = {}
    while left:
        root = min(left)
        local = {root: root}
        for depth in range(r+1):
            more = {}
            for u, x in local.items():
                for i, v in adj[u]:
                    if v not in left:
                        continue
                    z = s[i][x]
                    if v in local:
                        assert local[v] == z
                    elif depth < r:
                        assert more.setdefault(v, z) == z
                    else:
                        more[v] = z
            if not more or (m is not None and m*len(more) <= len(local)):
                break
            assert depth < r
            local.update(more)
        f.update(local)
        left.difference_update(local)
        left.difference_update(more)
    for u, x in f.items():
        for i, v in adj[u]:
            if v in f:
                assert s[i][x] == f[v]
    weights = Counter(f.values())
    layers = [{x for x, h in weights.items() if h > t}
              for t in range(max(weights.values(), default=0))]
    total = sum(map(len, layers))
    size = sum(cut(s, W) for W in layers)
    lost = len(U)-total
    assert total == len(f)
    if m is None:
        assert lost == 0
    else:
        assert m * lost <= len(U)
    assert size <= discrepancy(s, tau, set(f)) <= discrepancy(s, tau, U) + len(s)*lost
    return total, size, layers


def seam():
    # n = P + 2a. The two ends of length a are periodic copies of
    # consecutive intervals at the middle seam, until a walk of length a.
    bad = 0
    for a in range(1, 31):
        k = 2*a
        period = 4*k+6
        n = period+k
        s = graph(n, [(i, i+1) for i in range(n-1)])
        chi = tuple(x % period for x in range(n))
        assert period > 2*(k+1)
        U = set(range(a)) | set(range(n-a, n))
        assert cut(s, U) == 2
        tau = refine(s, chi, a-1)
        assert discrepancy(s, tau, U) == 0
        bad += 1
        tau = refine(s, chi, a)
        assert discrepancy(s, tau, U) == 2
        assert resolve(s, tau, U, k)[1] == 2
    print("sharp path seams", bad)


def graph_cuts():
    n = 5
    edges = tuple(combinations(range(n), 2))
    total = 0
    for mask in range(1 << len(edges)):
        s = graph(n, [e for i, e in enumerate(edges) if mask >> i & 1])
        tau = refine(s, base_colour(n, s, n+1), n)
        for z in range(1 << n):
            U = {i for i in range(n) if z >> i & 1}
            resolve(s, tau, U, n)
            total += 1
    print("five-vertex graph and set pairs", total)

def replicated():
    # Four identical three-vertex components with a parallel edge.
    # Nontrivial cancellations across components and collisions of images.
    n = 12
    s = graph(n, [(u, v) for i in range(0, n, 3)
                  for u, v in ((i, i+1), (i, i+1), (i+1, i+2))])
    tau = refine(s, base_colour(n, s, n+1), n)
    assert len(set(tau)) == 3
    strict = multi = 0
    for z in range(1 << n):
        U = {i for i in range(n) if z >> i & 1}
        _, size, W = resolve(s, tau, U, n)
        h = [sum(i in U for i in range(j, n, 3)) for j in range(3)]
        assert size == 2*abs(h[0]-h[1]) + abs(h[1]-h[2])
        strict += size < cut(s, U)
        multi += len(W) > 1
    assert strict and multi
    print("parallel copies", 2**n, "strict drops", strict, "multiple layers", multi)


def approximate():
    rng = Random(731)
    tests = discarded = 0
    for m in (1, 2, 3, 6, 10):
        n = 180
        s = graph(n, [(i, i+1) for i in range(n-1)])
        r = 0
        while n*m**r >= (m+1)**r:
            r += 1
        tau = refine(s, base_colour(n, s, r+1), r)
        for _ in range(24):
            U = set(rng.sample(range(n), rng.randrange(n//2, n+1)))
            t, _, _ = resolve(s, tau, U, r, m)
            tests += 1
            discarded += len(U)-t
    assert discarded
    print("logarithmic-radius trials", tests, "discarded vertices", discarded)


def widths(n, edges):
    full = (1 << n)-1
    boundary = [sum(((z >> i) ^ (z >> j)) & 1 for i, j in edges)
                for z in range(1 << n)]
    # Independently minimize over all proper binary covers, overlapping or disjoint.
    loose = boundary.copy()
    exact = boundary.copy()
    extra = 0
    for S in range(1, full+1):
        if S.bit_count() <= 1:
            continue
        loose[S] = exact[S] = len(edges)+1
        A = (S-1) & S
        while A:
            exact[S] = min(exact[S], max(boundary[S], exact[A], exact[S ^ A]))
            X = (A-1) & A
            while True:
                B = (S ^ A) | X
                loose[S] = min(loose[S], max(boundary[S], loose[A], loose[B]))
                if X:
                    extra += 1
                # The actual uncrossing inequalities for this split.
                L = [Z for Z in range(A+1) if Z & A == Z and Z | B == S]
                Z = min(L, key=boundary.__getitem__)
                assert all(boundary[T & Z] <= boundary[T] for T in range(A+1) if T & A == T)
                assert all(boundary[T & ~Z] <= boundary[T] for T in range(B+1) if T & B == T)
                if not X:
                    break
                X = (X-1) & A
            A = (A-1) & S
        assert exact[S] == loose[S]
    return extra


def hierarchy():
    total = 0
    for n in (3, 4):
        edges = tuple(combinations(range(n), 2))
        for z in range(1 << len(edges)):
            total += widths(n, [e for i, e in enumerate(edges) if z >> i & 1])
    for n in range(5, 8):
        total += widths(n, [(i, (i+1) % n) for i in range(n)] + [(0, 1)]*2)
    print("overlapping cover splits", total)


def grid():
    from math import isqrt
    cases = 0
    for n in range(2, 7):
        cells = list(range(n*n))
        edges = [(i, i+1) for i in cells if i % n < n-1]
        edges.extend((i, i+n) for i in cells if i+n < n*n)
        b = n*n//4
        p = isqrt(b-1)+1
        rng = Random(n)
        # Include all subsets on the smaller grids, then counts from repeated copies.
        subsets = (set(S) for k in range(1, b+1) for S in combinations(cells, k))
        if n <= 4:
            for S in subsets:
                perimeter = sum((u in S) != (v in S) for u, v in edges)
                assert perimeter**2 >= len(S)
                cases += 1
        for _ in range(1000):
            t = rng.randint(1, b)
            h = Counter(rng.choices(cells, k=t))
            values = [abs(h[u]-h[v]) for u, v in edges if h[u] != h[v]]
            assert sum(values[:p])**2 >= t
            assert 4 * sum(values[:p])**4 * b**3 >= t**4 * p**2
            cases += 1
    print("grid boundary and sparse directions", cases)


def packet_consistency():
    # Two positions of the same role and two ordered slots have two global
    # bijections. Two independent port permutations would incorrectly give four.
    from itertools import permutations
    perm = tuple(permutations(range(2)))
    allowed = [(a, b) for a in perm for b in perm if all(a[i] == b[i] for i in range(2))]
    assert len(allowed) == 2 and len(perm)**2 == 4
    print("coherent two-port assignments", len(allowed), "independent ones", len(perm)**2)


if __name__ == "__main__":
    seam()
    graph_cuts()
    replicated()
    approximate()
    hierarchy()
    grid()
    packet_consistency()
