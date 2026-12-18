import sys, json, random, time, math
sys.path.insert(0, "/tmp/fas")
from faslib import *
from run_cegar import build
from multiprocessing import Pool

def inner_minviol(n, arcs, cycles, K, rng, steps=4000, restarts=3):
    a = len(arcs)
    if any(len(c) < K for c in cycles): return 10**9, None
    arc_cycles = [[] for _ in range(a)]
    for ci, c in enumerate(cycles):
        for e in c: arc_cycles[e].append(ci)
    best = (10**9, None)
    for r in range(restarts):
        col = [rng.randrange(K) for _ in range(a)]
        cnt = [[0] * K for _ in cycles]
        for ci, c in enumerate(cycles):
            for e in c: cnt[ci][col[e]] += 1
        viol = [sum(1 for k in range(K) if cnt[ci][k] == 0) for ci in range(len(cycles))]
        tot = sum(viol)
        for s in range(steps):
            if tot == 0: break
            bad = [ci for ci in range(len(cycles)) if viol[ci] > 0]
            ci = rng.choice(bad)
            missing = [k for k in range(K) if cnt[ci][k] == 0]
            k = rng.choice(missing)
            # choose arc in cycle & set to k minimizing tot (random among best)
            bestmove = None; besttot = 10**9
            for e in cycles[ci]:
                if col[e] == k: continue
                delta = 0; old = col[e]
                for cj in arc_cycles[e]:
                    before = viol[cj]
                    after = before
                    if cnt[cj][old] == 1: after += 1
                    if cnt[cj][k] == 0: after -= 1
                    delta += after - before
                if tot + delta < besttot or (tot + delta == besttot and rng.random() < 0.3):
                    besttot = tot + delta; bestmove = e
            if bestmove is None: break
            e = bestmove; old = col[e]; col[e] = k
            for cj in arc_cycles[e]:
                cnt[cj][old] -= 1; cnt[cj][k] += 1
                viol[cj] = sum(1 for kk in range(K) if cnt[cj][kk] == 0)
            tot = besttot
        if tot < best[0]: best = (tot, list(col))
        if tot == 0: break
    return best

def anneal(args):
    spec, K, G, budget, seed = args
    rng = random.Random(seed)
    n, edges = build(spec, seed)
    a = len(edges)
    t0 = time.time()
    def evaluate(arcs):
        cycles = directed_cycles(n, arcs)
        v, col = inner_minviol(n, arcs, cycles, K, rng)
        return v, cycles
    arcs = [e if rng.random() < 0.5 else (e[1], e[0]) for e in edges]
    while directed_girth(n, arcs) < G:
        arcs = [e if rng.random() < 0.5 else (e[1], e[0]) for e in edges]
    cur, _ = evaluate(arcs)
    bestv = cur; it = 0
    print(f"[anneal {spec} K{K} s{seed}] start viol {cur}", flush=True)
    while time.time() - t0 < budget:
        it += 1
        T = 1.5 * max(0.05, 1 - (time.time() - t0) / budget)
        e = rng.randrange(a)
        old = arcs[e]; arcs[e] = (old[1], old[0])
        if directed_girth(n, arcs) < G:
            arcs[e] = old; continue
        v, cycles = evaluate(arcs)
        if v >= cur or rng.random() < math.exp(-(cur - v) / T):
            cur = v
            if v > bestv:
                bestv = v
                print(f"[anneal {spec} K{K} s{seed}] it {it} viol {v} t={time.time()-t0:.0f}s", flush=True)
                if v > 0:
                    sat, col, _ = rainbow_sat(n, arcs, K, cycles=cycles, tag=f"an{seed%89}", timeout=120)
                    if sat is False and directed_girth(n, arcs) >= G:
                        fn = f"/tmp/fas/FOUND_anneal_{spec}_{seed}_K{K}.json"
                        open(fn, "w").write(json.dumps({"n": n, "arcs": arcs, "girth": directed_girth(n, arcs), "K": K}))
                        return (spec, seed, "FOUND " + fn)
        else:
            arcs[e] = old
    return (spec, seed, f"done bestviol {bestv} iters {it}")

JOBS = [
    ("K55", 3, 3, 520, 101),
    ("rand5reg14", 3, 3, 520, 102),
    ("rand5reg16", 3, 3, 520, 103),
    ("circ5_16", 3, 3, 520, 104),
    ("triring7", 6, 6, 520, 105),
    ("hex4x4", 6, 6, 520, 106),
    ("subdiv:triring5", 6, 6, 520, 107),
    ("triring8", 6, 6, 520, 108),
]

if __name__ == "__main__":
    with Pool(8) as p:
        for r in p.imap_unordered(anneal, JOBS):
            print("RESULT", r, flush=True)
    print("ALL DONE")
