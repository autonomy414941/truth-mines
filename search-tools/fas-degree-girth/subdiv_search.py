import sys, json, random, time
sys.path.insert(0, "/tmp/fas")
from faslib import *
from cegar2 import at_most_k
import networkx as nx
from multiprocessing import Pool

def min_stretch(n, arcs, cycles, G=7, tag="st"):
    """ell_e in 1..3 via x_e,y_e (ell=1+x+y, y<=x). Minimize sum(x+y) s.t. each directed cycle len>=G.
    Returns (extra, ell list) or (None,None)."""
    a = len(arcs)
    # vars: x_e = e+1, y_e = a+e+1
    cons = []  # (edge list, need) : sum_{e in C}(x_e+y_e) >= need
    for C in cycles:
        need = G - len(C)
        if need > 0:
            if need > 2 * len(C): return None, None
            cons.append((list(C), need))
    base = []
    for e in range(a):
        base.append([-(a + e + 1), e + 1])  # y -> x
    # at-least constraints via sequential counters per cycle (small needs)
    def build(T, tagx):
        clauses = list(base); nv = 2 * a
        for (C, need) in cons:
            lits = []
            for e in C: lits += [e + 1, a + e + 1]
            m = len(lits); kk = need
            sidx = {}
            for i in range(m):
                for j in range(kk):
                    nv += 1; sidx[(i, j)] = nv
            for i in range(m):
                clauses.append([-lits[i], sidx[(i, 0)]])
                if i > 0:
                    clauses.append([-sidx[(i - 1, 0)], sidx[(i, 0)]])
                    for j in range(1, kk):
                        clauses.append([-lits[i], -sidx[(i - 1, j - 1)], sidx[(i, j)]])
                        clauses.append([-sidx[(i - 1, j)], sidx[(i, j)]])
            clauses.append([sidx[(m - 1, kk - 1)]])
        # sum(x+y) <= T
        nv = at_most_k(clauses, nv, list(range(1, 2 * a + 1)), T)
        return run_cadical(clauses, nv, tag=tagx, timeout=120)
    lo, hi, best = 0, 2 * a, None
    while lo <= hi:
        mid = (lo + hi) // 2
        sat, model = build(mid, tag)
        if sat is None: return None, None
        if sat:
            pos = set(x for x in model if x > 0)
            ell = [1 + (1 if e + 1 in pos else 0) + (1 if a + e + 1 in pos else 0) for e in range(a)]
            best = (sum(ell) - a, ell); hi = mid - 1
        else:
            lo = mid + 1
    return best if best else (None, None)

def trial(seed):
    rng = random.Random(seed)
    n = rng.choice([14, 16, 18, 20])
    G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
    if not nx.is_connected(G): return ("skip",)
    edges = list(G.edges())
    arcs = [e if rng.random() < 0.5 else (e[1], e[0]) for e in edges]
    a = len(arcs)
    cycles = directed_cycles(n, arcs)
    if len(cycles) > 60000: return ("manycyc", len(cycles))
    f, F = fas_exact(n, arcs, tag=f"sd{seed%83}f", timeout=120)
    if f is None: return ("fastimeout",)
    extra, ell = min_stretch(n, arcs, cycles, tag=f"sd{seed%79}s")
    if extra is None: return ("stretchfail", f)
    tot = a + extra
    if f * 7 > tot:
        # build subdivided orgraph and verify exactly
        narcs = []; nxt = n
        for e, (u, v) in enumerate(arcs):
            prev = u
            for _ in range(ell[e] - 1):
                narcs.append((prev, nxt)); prev = nxt; nxt += 1
            narcs.append((prev, v))
        g = directed_girth(nxt, narcs)
        f2, F2 = fas_exact(nxt, narcs, tag=f"sd{seed%71}v", timeout=300)
        return ("FOUND", json.dumps({"n": nxt, "arcs": narcs, "girth": g, "fas": f2, "base_n": n, "base_arcs": arcs, "ell": ell}))
    return ("ratio", n, f, tot, round(f / tot, 4))

if __name__ == "__main__":
    N = int(sys.argv[1]); base = int(sys.argv[2])
    best = (0, None); stats = {}
    with Pool(7) as p:
        for r in p.imap_unordered(trial, range(base, base + N), chunksize=4):
            stats[r[0]] = stats.get(r[0], 0) + 1
            if r[0] == "FOUND":
                fn = f"/tmp/fas/FOUND_subdiv_{base}.json"; open(fn, "w").write(r[1]); print("!! FOUND", fn, flush=True)
            if r[0] == "ratio" and r[4] > best[0]:
                best = (r[4], r); print("best", best, stats, flush=True)
    print("DONE", stats, "best", best)
