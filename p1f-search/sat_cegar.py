#!/usr/bin/env python3
"""SAT + CEGAR search for U-invariant perfect starters in Z_n.

Usage: sat_cegar.py n u max_seconds out_file [seed]
Variables = pair-orbits (items). Base clauses: exact cover of vertex
U-orbits and difference G-orbits. Loop: solve; for every representative d,
find cycles of F_0 u F_d; for each non-spanning cycle add a clause forbidding
the simultaneous choice of all items contributing an edge to that cycle.
"""
import sys, time
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType


def build(n, u):
    U = []
    x = 1
    while True:
        U.append(x)
        x = x * u % n
        if x == 1:
            break
    m = len(U)
    vorb = [0] * n
    vrep = []
    for v in range(1, n):
        if vorb[v]:
            continue
        vrep.append(v)
        for t in U:
            vorb[t * v % n] = len(vrep)
    vorb = [c - 1 for c in vorb]
    nv = len(vrep)
    gorb = [0] * n
    Drep = []
    for v in range(1, n):
        if gorb[v]:
            continue
        Drep.append(v)
        for t in U:
            gorb[t * v % n] = len(Drep)
            gorb[(-t * v) % n] = len(Drep)
    gorb = [c - 1 for c in gorb]
    ng = len(Drep)
    items = []  # (A,B,g,x,y)
    for A in range(nv):
        for B in range(A + 1, nv):
            for k in range(m):
                x = vrep[A]
                y = U[k] * vrep[B] % n
                items.append((A, B, gorb[(x - y) % n], x, y))
    return U, m, nv, ng, Drep, items


def main():
    n = int(sys.argv[1]); u = int(sys.argv[2])
    max_sec = float(sys.argv[3]); outpath = sys.argv[4]
    t_start = time.time()
    U, m, nv, ng, Drep, items = build(n, u)
    nitems = len(items)
    print(f"n={n} u={u} m={m} nv={nv} ng={ng} items={nitems}", flush=True)
    byV = [[] for _ in range(nv)]
    byG = [[] for _ in range(ng)]
    for i, (A, B, g, x, y) in enumerate(items):
        byV[A].append(i + 1); byV[B].append(i + 1); byG[g].append(i + 1)
    solver = Cadical195()
    top = nitems
    for col in byV + byG:
        enc_type = EncType.pairwise if len(col) <= 130 else EncType.seqcounter
        enc = CardEnc.equals(lits=col, bound=1, top_id=top, encoding=enc_type)
        for cl in enc.clauses:
            solver.add_clause(cl)
        top = max(top, enc.nv if hasattr(enc, "nv") and enc.nv else top)
        # CardEnc with top_id returns aux vars above top; advance conservatively
        if enc.clauses:
            top = max(top, max(abs(l) for cl in enc.clauses for l in cl))
    print(f"base clauses added, top var {top}, t={time.time()-t_start:.1f}s", flush=True)
    INF = n
    iters = 0
    total_cycle_clauses = 0
    while time.time() - t_start < max_sec:
        iters += 1
        if not solver.solve():
            print("UNSAT: no U-invariant perfect starter for this U", flush=True)
            return 3
        model = set(v for v in solver.get_model() if 0 < v <= nitems)
        sel = [v - 1 for v in model]
        if len(sel) != ng:
            print(f"FAIL internal: {len(sel)} items selected, expected {ng}")
            return 1
        # expand starter pairs; map pair -> item index
        pair_item = {}
        pairs = []
        for ii in sel:
            A, B, g, x, y = items[ii]
            for t in U:
                p = tuple(sorted((t * x % n, t * y % n)))
                pairs.append(p)
                pair_item[p] = ii
        # F0 partner
        p0 = [-1] * (n + 1)
        p0[0] = INF; p0[INF] = 0
        for (a, b) in pairs:
            p0[a] = b; p0[b] = a
        bad = 0
        new_clauses = []
        for d in Drep:
            pd = [-1] * (n + 1)
            pd[d] = INF; pd[INF] = d
            for (a, b) in pairs:
                x, y = (a + d) % n, (b + d) % n
                pd[x] = y; pd[y] = x
            seen = [False] * (n + 1)
            for s in range(n + 1):
                if seen[s]:
                    continue
                # walk the alternating cycle through s
                cyc = [s]
                seen[s] = True
                v = p0[s]
                while v != s:
                    seen[v] = True
                    cyc.append(v)
                    v = pd[v]
                    if v != s:
                        seen[v] = True
                        cyc.append(v)
                        v = p0[v]
                if len(cyc) < n + 1:
                    bad += 1
                    iset = set()
                    cycset = set(cyc)
                    for v in cyc:
                        w = p0[v]
                        if w != INF and v != INF:
                            iset.add(pair_item[tuple(sorted((v, w)))])
                        w = pd[v]
                        if w != INF and v != INF:
                            iset.add(pair_item[tuple(sorted(((v - d) % n, (w - d) % n)))])
                    if iset:
                        new_clauses.append([-(i + 1) for i in sorted(iset)])
        if bad == 0:
            with open(outpath, "w") as f:
                f.write(f"{n} {u}\n")
                for ii in sorted(sel):
                    A, B, g, x, y = items[ii]
                    f.write(f"{x} {y}\n")
            print(f"SOLUTION iters={iters} cycle_clauses={total_cycle_clauses} "
                  f"time={time.time()-t_start:.1f}s -> {outpath}", flush=True)
            return 0
        for cl in new_clauses:
            solver.add_clause(cl)
        total_cycle_clauses += len(new_clauses)
        if iters <= 5 or iters % 200 == 0:
            print(f"iter {iters}: bad_cycles={bad} new_clauses={len(new_clauses)} "
                  f"total_cycle_clauses={total_cycle_clauses} t={time.time()-t_start:.1f}s", flush=True)
    print(f"TIMEOUT iters={iters} cycle_clauses={total_cycle_clauses}", flush=True)
    return 2


if __name__ == "__main__":
    sys.exit(main())
