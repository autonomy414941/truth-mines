import sys, random, time, json, itertools
sys.path.insert(0, "/tmp/fas")
from faslib import *
from cegar import undirected_cycles, get_graph
from collections import defaultdict

def at_most_k(clauses, nv, lits, k):
    """lits: positive var ids. Add sequential counter sum<=k. Returns new nv."""
    m = len(lits)
    if k >= m: return nv
    if k == 0:
        for x in lits: clauses.append([-x])
        return nv
    sidx = {}
    for i in range(m - 1):
        for j in range(k):
            nv += 1; sidx[(i, j)] = nv
    clauses.append([-lits[0], sidx[(0, 0)]])
    for j in range(1, k): clauses.append([-sidx[(0, j)]])
    for i in range(1, m - 1):
        clauses.append([-lits[i], sidx[(i, 0)]])
        clauses.append([-sidx[(i - 1, 0)], sidx[(i, 0)]])
        for j in range(1, k):
            clauses.append([-lits[i], -sidx[(i - 1, j - 1)], sidx[(i, j)]])
            clauses.append([-sidx[(i - 1, j)], sidx[(i, j)]])
        clauses.append([-lits[i], -sidx[(i - 1, k - 1)]])
    clauses.append([-lits[m - 1], -sidx[(m - 2, k - 1)]])
    return nv

def cegar2(n, edges, K=6, G=6, maxlen=10, mincycles=60, maxiter=400, tag="c2", time_budget=1500):
    a = len(edges); t0 = time.time()
    ucyc = undirected_cycles(n, edges, maxlen)
    short = [c for c in ucyc if len(c[0]) < G]
    cand = [c for c in ucyc if len(c[0]) >= G]
    print(f"[{tag}] n={n} a={a} cycles<={maxlen} {len(ucyc)} short {len(short)} cand {len(cand)} mincyc {mincycles}", flush=True)
    def olit(e, s): return (e + 1) if s == +1 else -(e + 1)
    base = []
    for (eidx, signs) in short:
        base.append([-olit(e, s) for e, s in zip(eidx, signs)])
        base.append([olit(e, s) for e, s in zip(eidx, signs)])
    base.append([1])
    # indeg>=1, outdeg>=1
    inc = defaultdict(list); outc = defaultdict(list)
    for e, (u, v) in enumerate(edges):
        outc[u].append(e + 1); inc[u].append(-(e + 1))
        inc[v].append(e + 1); outc[v].append(-(e + 1))
    for v in range(n):
        base.append(inc[v]); base.append(outc[v])
    # realized vars
    nv0 = a
    rvar = {}  # (ci,d)->var
    for ci, (eidx, signs) in enumerate(cand):
        for d in (+1, -1):
            nv0 += 1; rvar[(ci, d)] = nv0
            lits = [olit(e, s * d) for e, s in zip(eidx, signs)]
            for L in lits: base.append([-nv0, L])
            base.append([-L for L in lits] + [nv0])
    # every edge on a realized cycle
    edge_cycles = defaultdict(list)
    for ci, (eidx, signs) in enumerate(cand):
        for e in eidx:
            edge_cycles[e] += [rvar[(ci, +1)], rvar[(ci, -1)]]
    for e in range(a):
        if edge_cycles[e]: base.append(edge_cycles[e])
    rvars = list(rvar.values())
    pool = []
    for it in range(maxiter):
        if time.time() - t0 > time_budget:
            print(f"[{tag}] budget iter {it} pool {len(pool)}", flush=True); return None
        clauses = list(base); nv = nv0
        # at least mincycles realized: sequential counter counting true rvars, O(m*mincycles)
        if mincycles > 0:
            m = len(rvars); kk = mincycles
            # s[i][j]: among first i+1 rvars at least j+1 true
            sidx = {}
            for i in range(m):
                for j in range(kk):
                    nv += 1; sidx[(i, j)] = nv
            for i in range(m):
                clauses.append([-rvars[i], sidx[(i, 0)]])
                if i > 0:
                    clauses.append([-sidx[(i - 1, 0)], sidx[(i, 0)]])
                    for j in range(1, kk):
                        clauses.append([-rvars[i], -sidx[(i - 1, j - 1)], sidx[(i, j)]])
                        clauses.append([-sidx[(i - 1, j)], sidx[(i, j)]])
            clauses.append([sidx[(m - 1, kk - 1)]])
        for col in pool:
            big = [rvar[(ci, d)] for ci, (eidx, signs) in enumerate(cand)
                   if len(set(col[e] for e in eidx)) < K for d in (+1, -1)]
            clauses.append(big)
        sat, model = run_cadical(clauses, nv, tag=f"{tag}m", timeout=600)
        if sat is None:
            print(f"[{tag}] iter {it} master timeout pool {len(pool)}", flush=True); return None
        if not sat:
            print(f"[{tag}] iter {it} master UNSAT pool {len(pool)}", flush=True)
            return "UNSAT0" if it == 0 else None
        pos = set(x for x in model if x > 0)
        present = set(abs(x) for x in model)
        arcs = [edges[e] if (e + 1) in pos else (edges[e][1], edges[e][0]) for e in range(a)]
        g = directed_girth(n, arcs)
        if g < G:
            missing = [e + 1 for e in range(a) if (e + 1) not in present]
            print(f"[{tag}] DIAG girth {g} < {G} iter {it}: missing orient vars {missing} modelvars {len(present)}/{nv}", flush=True)
            return None
        cycles = directed_cycles(n, arcs)
        sat2, col, _ = rainbow_sat(n, arcs, K, cycles=cycles, tag=f"{tag}r", timeout=600)
        if sat2 is False:
            print(f"[{tag}] FOUND iter {it} girth {g} ncycles {len(cycles)}", flush=True)
            return {"n": n, "arcs": arcs, "girth": g, "ncycles": len(cycles)}
        if sat2 is None:
            print(f"[{tag}] iter {it} rainbow timeout girth {g} ncycles {len(cycles)}", flush=True)
            return {"n": n, "arcs": arcs, "girth": g, "timeout": True}
        assert verify_rainbow(n, arcs, col, K)
        pool.append(col)
        if it % 10 == 0 or it < 5:
            print(f"[{tag}] iter {it} girth {g} ncycles {len(cycles)} pool {len(pool)} t={time.time()-t0:.0f}s", flush=True)
    return None

if __name__ == "__main__":
    spec = sys.argv[1]; seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    mincyc = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    budget = int(sys.argv[5]) if len(sys.argv) > 5 else 1500
    n, edges = get_graph(spec, seed)
    res = cegar2(n, edges, maxlen=maxlen, mincycles=mincyc, tag=f"{spec}_{seed}_m{mincyc}", time_budget=budget)
    if res:
        fn = f"/tmp/fas/CEGAR2_{spec}_{seed}.json"; open(fn, "w").write(json.dumps(res)); print("saved", fn)
