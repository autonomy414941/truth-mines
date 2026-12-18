import sys, random, time, json, os
sys.path.insert(0, "/tmp/fas")
from faslib import *
import networkx as nx
from multiprocessing import Pool

def named_graphs():
    gs = {}
    gs["desargues20"] = nx.generators.small.desargues_graph()
    gs["dodeca20"] = nx.generators.small.dodecahedral_graph()
    gs["heawood14"] = nx.generators.small.heawood_graph()
    gs["pappus18"] = nx.generators.small.pappus_graph()
    gs["mobiuskantor16"] = nx.generators.small.moebius_kantor_graph()
    gs["tutte46"] = nx.generators.small.tutte_graph()
    for n, k in [(10,2),(12,5),(14,3),(15,2),(16,3),(18,5),(20,3),(24,5)]:
        try: gs[f"GP{n}_{k}"] = nx.generators.small.generalized_petersen_graph(n, k)
        except Exception: pass
    out = {}
    for name, G in gs.items():
        nodes = list(G.nodes()); mp = {x:i for i,x in enumerate(nodes)}
        out[name] = (len(nodes), [(mp[u], mp[v]) for u,v in G.edges()])
    return out

NAMED = named_graphs()

def one_trial(args):
    seed, mode = args
    rng = random.Random(seed)
    if mode == "named":
        name = rng.choice(list(NAMED))
        n, edges = NAMED[name]
    else:
        n = rng.choice([20,22,24,24,26,28,30,32])
        G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
        if not nx.is_connected(G): return ("skip", None)
        edges = list(G.edges()); name = f"randcubic{n}"
    arcs = [e if rng.random() < 0.5 else (e[1], e[0]) for e in edges]
    g = directed_girth(n, arcs)
    if g < 6: return ("girth", g)
    # girth>=6 candidate: test rainbow 6
    cycles = directed_cycles(n, arcs)
    if len(cycles) > 200000: return ("toomanycycles", len(cycles))
    sat, col, _ = rainbow_sat(n, arcs, 6, cycles=cycles, tag=f"rb{seed%97}", timeout=60)
    if sat is False:
        return ("FOUND_A", json.dumps({"n": n, "name": name, "arcs": arcs, "girth": g, "ncycles": len(cycles)}))
    if sat is None:
        return ("timeout", json.dumps({"n": n, "name": name, "arcs": arcs, "girth": g, "ncycles": len(cycles)}))
    # also target B if girth>=7: compute fas
    if g >= 7:
        f, F = fas_exact(n, arcs, tag=f"fas{seed%89}", timeout=120)
        if f is not None and f * 7 > len(arcs):
            return ("FOUND_B", json.dumps({"n": n, "name": name, "arcs": arcs, "girth": g, "fas": f, "F": F}))
        return ("sat_g7", (name, g, f, len(arcs)))
    return ("sat", name)

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "rand"
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    base = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    t0 = time.time(); stats = {}
    with Pool(14) as p:
        for i, res in enumerate(p.imap_unordered(one_trial, [(base+i, mode) for i in range(N)], chunksize=8)):
            stats[res[0]] = stats.get(res[0], 0) + 1
            if res[0].startswith("FOUND") or res[0] == "timeout":
                fn = f"/tmp/fas/{res[0]}_{base}_{i}.json"
                open(fn, "w").write(res[1]); print("!!", res[0], fn, flush=True)
            if res[0] == "sat_g7":
                name, g, f, a = res[1]
                if f is not None and f * 7 >= a - 7:
                    print(f"g7 near: {name} girth{g} fas{f} a{a} ratio {f/a:.3f}", flush=True)
            if (i+1) % 200 == 0:
                print(f"{i+1}/{N} {time.time()-t0:.0f}s {stats}", flush=True)
    print("DONE", time.time()-t0, stats)
