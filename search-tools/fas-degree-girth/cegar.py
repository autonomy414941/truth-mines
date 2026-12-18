import sys, random, time, json, itertools
sys.path.insert(0, "/tmp/fas")
from faslib import *
import networkx as nx
from collections import defaultdict

def undirected_cycles(n, edges, maxlen):
    """Simple undirected cycles as (edge_indices tuple, signs tuple) with canon min vertex start,
    signs: +1 if traversal follows stored edge direction (u->v), -1 otherwise. One direction only."""
    adj = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i, +1)); adj[v].append((u, i, -1))
    cycles = []
    for s in range(n):
        stack = [(s, [s], [], [])]
        while stack:
            u, path, eidx, signs = stack.pop()
            for (v, i, sg) in adj[u]:
                if v == s and len(path) >= 3:
                    # fix direction: second vertex < last vertex to avoid reverse dup
                    if path[1] < path[-1]:
                        cycles.append((tuple(eidx + [i]), tuple(signs + [sg])))
                elif v > s and v not in path and len(path) < maxlen:
                    stack.append((v, path + [v], eidx + [i], signs + [sg]))
    return cycles

def cegar(n, edges, K=6, G=6, maxlen=12, maxiter=200, tag="ceg", seed=0, time_budget=1500):
    a = len(edges)
    t0 = time.time()
    ucyc = undirected_cycles(n, edges, maxlen)
    short = [c for c in ucyc if len(c[0]) < G]
    cand = [c for c in ucyc if len(c[0]) >= G]
    print(f"[{tag}] n={n} a={a} undirected cycles<={maxlen}: {len(ucyc)} short {len(short)} cand {len(cand)}", flush=True)
    # orientation var for edge e: e+1 ; true = as stored (u->v)
    def olit(e, want_sign):
        # literal asserting orientation follows traversal sign want_sign (+1 stored dir, -1 reversed)
        return (e + 1) if want_sign == +1 else -(e + 1)
    girth_clauses = []
    for (eidx, signs) in short:
        girth_clauses.append([-olit(e, s) for e, s in zip(eidx, signs)])   # forbid cyclic one way
        girth_clauses.append([olit(e, s) for e, s in zip(eidx, signs)])    # forbid cyclic other way
    girth_clauses.append([1])  # fix edge0 orientation
    pool = []  # colorings: list per edge
    for it in range(maxiter):
        if time.time() - t0 > time_budget:
            print(f"[{tag}] time budget at iter {it}", flush=True); return None
        clauses = list(girth_clauses)
        nv = a
        # for each pool coloring: big OR of Tseitin vars
        for col in pool:
            big = []
            for (eidx, signs) in cand:
                cols = set(col[e] for e in eidx)
                if len(cols) == K:  # this cycle sees all colors under col: not a witness
                    continue
                for d in (+1, -1):
                    nv += 1; t = nv; big.append(t)
                    for e, s in zip(eidx, signs):
                        clauses.append([-t, olit(e, s * d)])
            clauses.append(big)
        sat, model = run_cadical(clauses, nv, tag=f"{tag}m", timeout=300)
        if sat is None:
            print(f"[{tag}] iter {it}: master timeout pool={len(pool)}", flush=True); return None
        if not sat:
            print(f"[{tag}] iter {it}: master UNSAT pool={len(pool)} -- no orientation (witness len<={maxlen}) breaks all", flush=True)
            return None
        pos = set(x for x in model if x > 0)
        arcs = [edges[e] if (e + 1) in pos else (edges[e][1], edges[e][0]) for e in range(a)]
        g = directed_girth(n, arcs)
        assert g >= G, (g, arcs)
        cycles = directed_cycles(n, arcs)
        sat2, col, _ = rainbow_sat(n, arcs, K, cycles=cycles, tag=f"{tag}r", timeout=300)
        if sat2 is False:
            print(f"[{tag}] FOUND iter {it} girth {g} ncycles {len(cycles)}", flush=True)
            return {"n": n, "arcs": arcs, "girth": g, "ncycles": len(cycles)}
        if sat2 is None:
            print(f"[{tag}] iter {it}: rainbow timeout girth {g} ncycles {len(cycles)}", flush=True)
            return {"n": n, "arcs": arcs, "girth": g, "timeout": True}
        # sanity: new coloring must be rainbow on current arcs; add to pool
        assert verify_rainbow(n, arcs, col, K)
        pool.append(col)
        print(f"[{tag}] iter {it}: girth {g} ncycles {len(cycles)} pool {len(pool)} t={time.time()-t0:.0f}s", flush=True)
    return None

def get_graph(spec, seed):
    rng = random.Random(seed)
    if spec == "desargues20":
        G = nx.generators.small.desargues_graph()
    elif spec == "dodeca20":
        G = nx.generators.small.dodecahedral_graph()
    elif spec.startswith("GP"):
        _, n, k = spec.split("_"); G = nx.generators.small.generalized_petersen_graph(int(n), int(k))
    elif spec.startswith("randcubic"):
        n = int(spec[9:]); G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
        while not nx.is_connected(G):
            G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
    elif spec.startswith("subcubic"):
        # random subcubic biconnected: start cubic (if odd n, cubic n+1 minus vertex...) simpler: take cubic, delete rng edges keeping min deg>=2 & connected
        n = int(spec[8:])
        base = n if n % 2 == 0 else n + 1
        G = nx.random_regular_graph(3, base, seed=rng.randrange(10**9))
        if base != n:
            G.remove_node(base - 1)
        # delete a few edges keeping 2-connected-ish (just connected, min deg 2)
        for _ in range(rng.randint(1, 4)):
            es = [e for e in G.edges() if G.degree(e[0]) > 2 and G.degree(e[1]) > 2]
            if not es: break
            e = rng.choice(es); G.remove_edge(*e)
            if not nx.is_connected(G): G.add_edge(*e); break
    nodes = sorted(G.nodes()); mp = {x: i for i, x in enumerate(nodes)}
    return len(nodes), [(mp[u], mp[v]) for u, v in G.edges()]

if __name__ == "__main__":
    spec = sys.argv[1]; seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 1500
    n, edges = get_graph(spec, seed)
    res = cegar(n, edges, maxlen=maxlen, tag=f"{spec}_{seed}", seed=seed, time_budget=budget)
    if res:
        fn = f"/tmp/fas/CEGAR_{spec}_{seed}.json"; open(fn, "w").write(json.dumps(res)); print("saved", fn)
