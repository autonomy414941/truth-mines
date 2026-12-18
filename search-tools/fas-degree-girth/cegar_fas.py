import sys, random, time, json
sys.path.insert(0, "/tmp/fas")
from faslib import *
from cegar import undirected_cycles
from collections import defaultdict

def cegar_fas(n, edges, G=7, maxlen=10, maxiter=300, tag="cf", time_budget=1200):
    """Seek orientation with directed girth>=G and fas > a/G. Pool = small FAS edge-sets to break."""
    a = len(edges); t0 = time.time()
    bound = a // G  # seek fas > a/G i.e. >= bound+1 when G∤a careful: fas*G>a
    ucyc = undirected_cycles(n, edges, maxlen)
    short = [c for c in ucyc if len(c[0]) < G]
    cand = [c for c in ucyc if len(c[0]) >= G]
    print(f"[{tag}] n={n} a={a} G={G} need fas*G>{a} cycles<={maxlen} {len(ucyc)} short {len(short)} cand {len(cand)}", flush=True)
    def olit(e, s): return (e + 1) if s == +1 else -(e + 1)
    base = []
    for (eidx, signs) in short:
        base.append([-olit(e, s) for e, s in zip(eidx, signs)])
        base.append([olit(e, s) for e, s in zip(eidx, signs)])
    base.append([1])
    inc = defaultdict(list); outc = defaultdict(list)
    for e, (u, v) in enumerate(edges):
        outc[u].append(e + 1); inc[u].append(-(e + 1))
        inc[v].append(e + 1); outc[v].append(-(e + 1))
    for v in range(n):
        base.append(inc[v]); base.append(outc[v])
    nv0 = a; rvar = {}
    for ci, (eidx, signs) in enumerate(cand):
        for d in (+1, -1):
            nv0 += 1; rvar[(ci, d)] = nv0
            lits = [olit(e, s * d) for e, s in zip(eidx, signs)]
            for L in lits: base.append([-nv0, L])
            base.append([-L for L in lits] + [nv0])
    edge_cycles = defaultdict(list)
    for ci, (eidx, signs) in enumerate(cand):
        for e in eidx: edge_cycles[e] += [rvar[(ci, +1)], rvar[(ci, -1)]]
    for e in range(a):
        if edge_cycles[e]: base.append(edge_cycles[e])
    pool = []  # FAS edge-index sets
    best = (0, None)
    for it in range(maxiter):
        if time.time() - t0 > time_budget:
            print(f"[{tag}] budget iter {it} pool {len(pool)} bestfas {best[0]}", flush=True); return None
        clauses = list(base)
        for F in pool:
            big = [rvar[(ci, d)] for ci, (eidx, signs) in enumerate(cand)
                   if all(e not in F for e in eidx) for d in (+1, -1)]
            clauses.append(big)
        sat, model = run_cadical(clauses, nv0, tag=f"{tag}m", timeout=300)
        if sat is None:
            print(f"[{tag}] iter {it} master timeout pool {len(pool)}", flush=True); return None
        if not sat:
            print(f"[{tag}] iter {it} master UNSAT pool {len(pool)} bestfas {best[0]}", flush=True); return None
        pos = set(x for x in model if x > 0)
        present = set(abs(x) for x in model)
        arcs = [edges[e] if (e + 1) in pos else (edges[e][1], edges[e][0]) for e in range(a)]
        g = directed_girth(n, arcs)
        if g < G:
            missing = [e + 1 for e in range(a) if (e + 1) not in present]
            print(f"[{tag}] DIAG girth {g}<{G} missing {missing}", flush=True); return None
        f, F = fas_exact(n, arcs, tag=f"{tag}f", timeout=300)
        if f is None:
            print(f"[{tag}] iter {it} fas timeout girth {g}", flush=True); return None
        if f > best[0]: best = (f, arcs)
        if f * G > a:
            print(f"[{tag}] FOUND iter {it} girth {g} fas {f} a {a}", flush=True)
            return {"n": n, "arcs": arcs, "girth": g, "fas": f, "F": F}
        assert verify_fas(n, arcs, F)
        pool.append(set(F))
        if it % 10 == 0 or it < 5:
            print(f"[{tag}] iter {it} girth {g} fas {f} (need >{a/G:.2f}) best {best[0]} pool {len(pool)} t={time.time()-t0:.0f}s", flush=True)
    return None
