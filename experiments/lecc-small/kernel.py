#!/usr/bin/env python3
"""Galvin kernel-method test for d-edge-choosability of a d-regular graph G.

An orientation D of the line graph L(G) with every out-degree <= d-1 that is
kernel-perfect proves ch'(G) <= d (Bondy-Boppana-Siegel / Galvin).  Every
kernel-perfect orientation orients each vertex clique transitively, and the
out-degree bound forces pos_u(e) + pos_v(e) = d-1 for every edge e = uv, where
pos_v(e) in {0..d-1} is the rank of e in the transitive order at v (0 = sink).
So the candidates are exactly the "position assignments" enumerated here.

Kernel of D[S] for S a set of edges = a matching K in S such that every
f in S\\K has an endpoint v matched in K by k with pos_v(k) < pos_v(f)
(a stable matching where each vertex prefers lower positions).

Stage 1 filter: an odd cycle of G whose preferences are cyclic has no kernel.
Stage 2: exhaustive check over all edge subsets (only for small m).
"""
import sys
import itertools
import networkx as nx


def position_assignments(n, edges, d, limit=None):
    m = len(edges)
    inc = [[] for _ in range(n)]
    for k, (a, b) in enumerate(edges):
        inc[a].append(k)
        inc[b].append(k)
    order = sorted(range(m), key=lambda k: (min(edges[k]), max(edges[k])))
    used = [0] * n  # bitmask of positions used at vertex
    a = [-1] * m
    out = []

    def rec(i):
        if limit is not None and len(out) >= limit:
            return
        if i == m:
            out.append(tuple(a))
            return
        k = order[i]
        u, v = edges[k]  # u < v
        for x in range(d):
            y = d - 1 - x
            if (used[u] >> x) & 1 or (used[v] >> y) & 1:
                continue
            used[u] |= 1 << x
            used[v] |= 1 << y
            a[k] = x
            rec(i + 1)
            used[u] &= ~(1 << x)
            used[v] &= ~(1 << y)
        a[k] = -1

    rec(0)
    return out


def pos(edges, a, k, v):
    u, w = edges[k]
    return a[k] if v == u else len_d[0] - 1 - a[k]


len_d = [0]


def odd_cycles(G):
    """All simple odd cycles as vertex lists (each once, up to rotation/reflection)."""
    cycles = []
    for c in nx.simple_cycles(G.to_directed()):
        if len(c) >= 3 and len(c) % 2 == 1:
            # canonical: start at min, direction with smaller second element
            i = c.index(min(c))
            c2 = c[i:] + c[:i]
            if c2[1] < c2[-1]:
                cycles.append(c2)
    return cycles


def make_checker(n, edges, d):
    eid = {}
    for k, (u, v) in enumerate(edges):
        eid[(u, v)] = k
        eid[(v, u)] = k
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    cyc = odd_cycles(G)
    cyc_e = []
    for c in cyc:
        L = len(c)
        es = [eid[(c[i], c[(i + 1) % L])] for i in range(L)]
        cyc_e.append((c, es))

    def P(a, k, v):
        u, w = edges[k]
        return a[k] if v == u else d - 1 - a[k]

    def cyclic_odd_cycle(a):
        for c, es in cyc_e:
            L = len(c)
            # at vertex c[i], edges es[i-1] (back) and es[i] (forward)
            fwd = 0
            for i in range(L):
                v = c[i]
                if P(a, es[i], v) < P(a, es[i - 1], v):
                    fwd += 1
            if fwd == 0 or fwd == L:
                return c
        return None

    inc = [[] for _ in range(n)]
    for k, (u, v) in enumerate(edges):
        inc[u].append(k)
        inc[v].append(k)

    def has_kernel(a, S):
        # backtracking search for a stable matching inside edge set S (bitmask)
        es = [k for k in range(len(edges)) if S >> k & 1]
        # order edges; decide in/out; prune when an 'out' edge cannot be dominated
        partner = [-1] * n  # edge index matched at vertex

        def dominated(f):
            u, w = edges[f]
            for v in (u, w):
                k = partner[v]
                if k >= 0 and P(a, k, v) < P(a, f, v):
                    return True
            return False

        def rec(i, outs):
            if i == len(es):
                return all(dominated(f) for f in outs)
            f = es[i]
            u, w = edges[f]
            if partner[u] < 0 and partner[w] < 0:
                partner[u] = partner[w] = f
                if rec(i + 1, outs):
                    partner[u] = partner[w] = -1
                    return True
                partner[u] = partner[w] = -1
            return rec(i + 1, outs + [f])

        return rec(0, [])

    def kernel_perfect(a, max_m=22):
        m = len(edges)
        if m > max_m:
            return None
        for S in range(1, 1 << m):
            if not has_kernel(a, S):
                return S
        return 0

    return cyclic_odd_cycle, kernel_perfect


def main():
    max_full = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    for line in sys.stdin:
        s = line.strip()
        if not s:
            continue
        G = nx.from_graph6_bytes(s.encode())
        n = G.number_of_nodes()
        edges = sorted((min(u, v), max(u, v)) for u, v in G.edges())
        d = max(dict(G.degree()).values())
        len_d[0] = d
        A = position_assignments(n, edges, d)
        cyc_check, kp = make_checker(n, edges, d)
        surv = [a for a in A if cyc_check(a) is None]
        res = 'n/a'
        if surv and len(edges) <= max_full:
            res = 'none-kp'
            for a in surv:
                bad = kp(a, max_full)
                if bad == 0:
                    res = 'KERNEL-PERFECT ' + ''.join(map(str, a))
                    break
        print(s, n, d, 'assignments', len(A), 'odd-cycle-survivors', len(surv), res, flush=True)


if __name__ == "__main__":
    main()
