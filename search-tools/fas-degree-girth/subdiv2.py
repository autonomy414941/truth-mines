import sys, json, random
sys.path.insert(0, "/tmp/fas")
from faslib import *
from subdiv_search import min_stretch
import networkx as nx
from multiprocessing import Pool

def trial(seed):
    rng = random.Random(seed)
    n = rng.choice([14, 16, 18])
    G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
    if not nx.is_connected(G): return ("skip",)
    edges = list(G.edges()); a = len(edges)
    best = None
    for t in range(40):
        arcs = [e if rng.random() < 0.5 else (e[1], e[0]) for e in edges]
        g = directed_girth(n, arcs)
        if g < 5: continue
        f, F = fas_exact(n, arcs, tag=f"s2{seed%83}f", timeout=60)
        if f is None: continue
        if best is None or f > best[0]: best = (f, arcs, g)
        if f * 7 > a:  # worth stretching
            cycles = directed_cycles(n, arcs)
            extra, ell = min_stretch(n, arcs, cycles, tag=f"s2{seed%79}s")
            if extra is not None and f * 7 > a + extra:
                narcs = []; nxt = n
                for e, (u, v) in enumerate(arcs):
                    prev = u
                    for _ in range(ell[e] - 1):
                        narcs.append((prev, nxt)); prev = nxt; nxt += 1
                    narcs.append((prev, v))
                gg = directed_girth(nxt, narcs)
                f2, F2 = fas_exact(nxt, narcs, tag=f"s2{seed%71}v", timeout=300)
                if gg >= 7 and f2 is not None and f2 * 7 > len(narcs):
                    return ("FOUND", json.dumps({"n": nxt, "arcs": narcs, "girth": gg, "fas": f2, "F": F2}))
                return ("nearverify", n, f, a + extra, gg, f2)
            return ("stretchexcess", n, f, a, extra)
    if best: return ("best", n, best[0], a, best[2])
    return ("nog5",)

if __name__ == "__main__":
    N = int(sys.argv[1]); base = int(sys.argv[2])
    stats = {}; bestf = {}
    with Pool(7) as p:
        for r in p.imap_unordered(trial, range(base, base + N), chunksize=2):
            stats[r[0]] = stats.get(r[0], 0) + 1
            if r[0] == "FOUND":
                fn = f"/tmp/fas/FOUND_subdiv2_{base}.json"; open(fn, "w").write(r[1]); print("!! FOUND", fn, flush=True)
            if r[0] in ("nearverify", "stretchexcess"):
                print(r, flush=True)
            if r[0] == "best":
                k = (r[1], r[3])
                if r[2] > bestf.get(k, 0): bestf[k] = r[2]; print("bestfas", bestf, flush=True)
    print("DONE", stats, bestf)
