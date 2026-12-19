#!/usr/bin/env python3
"""Decide k-edge-choosability of G via admissible colour classes of L(G).

Top level only.  A colour class I (vertices of L(G) whose list contains c) is
refuted if some maximal independent J of H[I] leaves (H - J, k - 1_{I \\ J})
paintable (paintable implies choosable).  The remaining classes over-approximate
the admissible ones, so:
  * if every exact pairwise-intersecting multiset cover (each vertex covered k
    times) by unrefuted classes is properly colourable, G is k-edge-choosable;
  * any non-colourable cover is itself a bad k-list assignment of L(G).
Criticality (each H - v choosable, checked here by paintability of H - v) lets
classes be restricted to sets inducing no isolated vertex.  Solver queries that
exceed the optional budget (environment PAINT_BUDGET) count as not paintable,
which only enlarges the candidate set and keeps both conclusions sound.

Usage: classes_top.py g6 [k|-] [paint-exe|-] [plain]
Build the solver next to this script first:
    gcc -O2 -o paint paint.c && gcc -O2 -DTB=3 -o paint3 paint.c
(k > 3 uses the 3-bit-token build paint3.)
"""
import sys, os, time, subprocess, threading
import networkx as nx
from choose import line_graph_adj, bits, popc

def maximal_indep(adj, I):
    out = []
    def rec(R, P, X):
        if P == 0:
            if X == 0:
                out.append(R)
            return
        v = (P & -P).bit_length() - 1
        rec(R | (1 << v), P & ~adj[v] & ~(1 << v), X & ~adj[v])
        rec(R, P & ~(1 << v), X | (1 << v))
    rec(0, I, 0)
    return out

TB = 2  # token bits per vertex; must match the solver build (-DTB)

def state(tokens):
    s = 0
    for v, t in tokens.items():
        s |= t << (TB * v)
    return s

def colourable(classes, adj, verts):
    opts = {v: [i for i, C in enumerate(classes) if C >> v & 1] for v in verts}
    used = [0] * len(classes)
    order = sorted(verts, key=lambda v: len(opts[v]))
    def rec(k):
        if k == len(order):
            return True
        v = order[k]
        for i in opts[v]:
            if not (used[i] & adj[v]):
                used[i] |= 1 << v
                if rec(k + 1):
                    return True
                used[i] &= ~(1 << v)
        return False
    return rec(0)

def main():
    g6 = sys.argv[1]
    G = nx.from_graph6_bytes(g6.encode())
    k = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] != '-' else max(d for _, d in G.degree())
    global TB
    TB = 2 if k <= 3 else 3
    exe = sys.argv[3] if len(sys.argv) > 3 and sys.argv[3] != '-' else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'paint' if TB == 2 else 'paint3')
    if len(sys.argv) > 4 and sys.argv[4] == 'plain':
        # test mode: decide k-choosability of G itself rather than of L(G)
        E = sorted(G.nodes())
        adj = [0] * len(E)
        for u, v in G.edges():
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    else:
        E, adj = line_graph_adj(G)
    N = len(adj)
    full = (1 << N) - 1
    t0 = time.time()
    proc = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True, bufsize=1 << 20)
    proc.stdin.write('%d 0\n' % N + '\n'.join(map(str, adj)) + '\n')
    MARK = str((1 << 64) - 1)

    def ask(qs):
        """One round of queries to the persistent solver (memo is kept)."""
        def writer():
            proc.stdin.write('\n'.join(map(str, qs + [MARK])) + '\n')
            proc.stdin.flush()
        th = threading.Thread(target=writer)
        th.start()
        out = []
        while True:
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError('solver died: ' + proc.stderr.read())
            line = line.strip()
            if line == 'END':
                break
            out.append(line == '1')
        th.join()
        assert len(out) == len(qs)
        return out

    # criticality: every H - v paintable
    crit = ask([state({u: k for u in range(N) if u != v}) for v in range(N)])
    crit_ok = all(crit)
    print('all H-v paintable:', crit_ok, '%.1fs' % (time.time() - t0), flush=True)
    if not crit_ok:
        # without criticality every nonempty class stays a candidate (still sound)
        print('criticality not certified; keeping classes with isolated vertices', flush=True)

    def query_for(I, J):
        tok = {}
        for u in range(N):
            if not (J >> u & 1):
                tok[u] = k - (1 if I >> u & 1 else 0)
        return state(tok)

    # lazy rounds: largest maximal independent sets first; a class leaves as soon
    # as one J refutes it, and only unrefuted classes are queried again
    pending = []
    for I in range(1, 1 << N):
        if crit_ok and any(not (adj[v] & I) for v in bits(I)):
            continue
        Js = sorted(maximal_indep(adj, I), key=popc, reverse=True)
        pending.append((I, Js))
    print('candidate classes', len(pending), '%.1fs' % (time.time() - t0), flush=True)
    adm = []
    rnd = 0
    nq = 0
    while pending:
        qs = [query_for(I, Js[0]) for I, Js in pending]
        nq += len(qs)
        ans = ask(qs)
        nxt = []
        for (I, Js), a in zip(pending, ans):
            if a:
                continue  # refuted
            if len(Js) == 1:
                adm.append(I)  # every J failed (or ran out of budget): unrefuted
            else:
                nxt.append((I, Js[1:]))
        pending = nxt
        rnd += 1
        print('  round %d: %d classes still pending, %d unrefuted' % (rnd, len(pending), len(adm)), flush=True)
        # exact pairwise-intersecting multiset covers.  Branch on the live vertex with
        # the fewest usable classes and choose all of its remaining classes at once
        # (as a multiset); a vertex is then dead and classes through it are unusable,
        # so every class is chosen exactly at its first processed vertex.
        from itertools import combinations_with_replacement
    def cover_search(adm, limit):
        adm = [C for C in adm if popc(C) >= 2]  # a singleton cannot meet kN incidences
        dem = [k] * N
        chosen = []
        stats = {'covers': 0, 'bad': None, 'nodes': 0, 'aborted': False}
        def rec(dead, U):
            # U: classes avoiding dead vertices and meeting every chosen class
            if stats['bad'] or stats['aborted']:
                return
            stats['nodes'] += 1
            if limit and stats['nodes'] > limit:
                stats['aborted'] = True
                return
            live = [v for v in range(N) if not (dead >> v & 1)]
            if not live:
                stats['covers'] += 1
                if not colourable(chosen, adj, list(range(N))):
                    stats['bad'] = list(chosen)
                return
            best, bestc = None, None
            for v in live:
                cv = [C for C in U if C >> v & 1]
                if len(cv) == 0:
                    return  # v can no longer reach its demand
                if best is None or len(cv) < len(bestc):
                    best, bestc = v, cv
            v = best
            r = dem[v]
            for combo in combinations_with_replacement(range(len(bestc)), r):
                cs = [bestc[i] for i in combo]
                if any(not (a & b) for a in cs for b in cs):
                    continue
                use = {}
                for C in cs:
                    for u in bits(C):
                        use[u] = use.get(u, 0) + 1
                if any(use[u] > dem[u] for u in use):
                    continue
                for u in use:
                    dem[u] -= use[u]
                chosen.extend(cs)
                nd = dead
                for u in range(N):
                    if dem[u] == 0:
                        nd |= 1 << u
                U2 = [C for C in U if not (C & nd) and all(C & D for D in cs)]
                rec(nd, U2)
                del chosen[len(chosen) - len(cs):]
                for u in use:
                    dem[u] += use[u]
                if stats['bad'] or stats['aborted']:
                    return
        rec(0, adm)
        return stats

    # escalation passes: retry every J of each unrefuted class with larger budgets
    budget0 = int(os.environ.get('PAINT_BUDGET', '0'))
    node_limit = int(os.environ.get('COVER_NODE_LIMIT', '50000'))
    stats = None
    for mult in ([30, 1000] if budget0 else []):
        if not adm:
            break
        stats = cover_search(adm, node_limit)
        print('  cover search with %d classes: %s' % (len(adm), 'aborted' if stats['aborted'] else 'complete'),
              'nodes', stats['nodes'], '%.1fs' % (time.time() - t0), flush=True)
        if not stats['aborted']:
            break
        proc.stdin.write('%d\n%d\n' % ((1 << 64) - 2, budget0 * mult))
        pending = [(I, sorted(maximal_indep(adj, I), key=popc, reverse=True)) for I in adm]
        adm = []
        while pending:
            qs = [query_for(I, Js[0]) for I, Js in pending]
            nq += len(qs)
            ans = ask(qs)
            nxt = []
            for (I, Js), a in zip(pending, ans):
                if a:
                    continue
                if len(Js) == 1:
                    adm.append(I)
                else:
                    nxt.append((I, Js[1:]))
            pending = nxt
        print('  budget x%d: %d unrefuted' % (mult, len(adm)), '%.1fs' % (time.time() - t0), flush=True)
    proc.stdin.close()
    proc.wait()
    print('solver done', proc.stderr.read().strip(), 'queries', nq, '%.1fs' % (time.time() - t0), flush=True)
    print('unrefuted classes', len(adm), flush=True)
    if stats is None or stats['aborted']:
        stats = cover_search(adm, 0)
    if len(adm) <= 60:
        for I in adm:
            print('  ', [E[v] for v in bits(I)])
    print('covers checked', stats['covers'], 'search nodes', stats['nodes'], '%.1fs' % (time.time() - t0))
    if stats['bad']:
        print('BAD LIST ASSIGNMENT FOUND (colour classes):')
        for C in stats['bad']:
            print('  ', [E[v] for v in bits(C)])
        print(g6, 'k=%d' % k, 'NOT_CHOOSABLE')
    else:
        print(g6, 'k=%d' % k, 'CHOOSABLE')

if __name__ == '__main__':
    main()
