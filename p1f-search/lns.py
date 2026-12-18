#!/usr/bin/env python3
"""Large-neighborhood search: annealer best state + exact repair.

Usage: lns.py n u bestfile seconds node_budget free_target seed out_file
Loop: choose a free set hitting every bad cycle (and every duplicated
difference orbit), keep the rest as preset for the exact backtracker
(search binary), try to complete. Repeat with varied free sets.
"""
import sys, os, random, subprocess, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sat_cegar import build

HERE = os.path.dirname(os.path.abspath(__file__))


def load_items(path, items):
    with open(path) as f:
        toks = [int(t) for t in f.read().split()]
    reps = list(zip(toks[2::2], toks[3::2]))
    byrep = {(x, y): i for i, (A, B, g, x, y) in enumerate(items)}
    sel = []
    for (x, y) in reps:
        if (x, y) in byrep:
            sel.append(byrep[(x, y)])
        else:
            raise ValueError(f"rep {(x,y)} not an item rep")
    return sel


def analyze(n, U, Drep, items, sel):
    """Return (bad_cycles_item_sets, dup_g_groups)."""
    INF = n
    pair_item = {}
    pairs = []
    for ii in sel:
        A, B, g, x, y = items[ii]
        for t in U:
            p = tuple(sorted((t * x % n, t * y % n)))
            pairs.append(p)
            pair_item[p] = ii
    p0 = [-1] * (n + 1)
    p0[0] = INF; p0[INF] = 0
    for (a, b) in pairs:
        p0[a] = b; p0[b] = a
    bad = []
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
            cyc = [s]; seen[s] = True
            v = p0[s]
            while v != s:
                seen[v] = True; cyc.append(v)
                v = pd[v]
                if v != s:
                    seen[v] = True; cyc.append(v); v = p0[v]
            if len(cyc) < n + 1:
                iset = set()
                for v in cyc:
                    w = p0[v]
                    if w != INF and v != INF:
                        iset.add(pair_item[tuple(sorted((v, w)))])
                    w = pd[v]
                    if w != INF and v != INF:
                        iset.add(pair_item[tuple(sorted(((v - d) % n, (w - d) % n)))])
                bad.append(iset)
    ggroups = {}
    for ii in sel:
        ggroups.setdefault(items[ii][2], []).append(ii)
    dups = [v for v in ggroups.values() if len(v) > 1]
    return bad, dups


def main():
    n = int(sys.argv[1]); u = int(sys.argv[2]); bestfile = sys.argv[3]
    seconds = float(sys.argv[4]); node_budget = sys.argv[5]
    free_target = int(sys.argv[6]); seed = int(sys.argv[7]); outpath = sys.argv[8]
    rng = random.Random(seed)
    U, m, nv, ng, Drep, items = build(n, u)
    sel = load_items(bestfile, items)
    bad, dups = analyze(n, U, Drep, items, sel)
    print(f"best state: {len(sel)} items, bad cycles={len(bad)}, dup g groups={len(dups)}", flush=True)
    t0 = time.time()
    attempt = 0
    stats = {}
    while time.time() - t0 < seconds:
        attempt += 1
        free = set()
        for iset in bad:
            free.add(rng.choice(sorted(iset)))
            if rng.random() < 0.3 and len(iset) > 1:
                free.add(rng.choice(sorted(iset)))
        for grp in dups:
            keep_one = rng.choice(grp)
            for ii in grp:
                if ii != keep_one:
                    free.add(ii)
        F = free_target + rng.randint(-2, 3)
        pool = [ii for ii in sel if ii not in free]
        rng.shuffle(pool)
        while len(free) < F and pool:
            free.add(pool.pop())
        kept = [ii for ii in sel if ii not in free]
        preset = f"/tmp/lns_preset_{seed}.txt"
        with open(preset, "w") as f:
            f.write(f"{n} {u}\n")
            for ii in kept:
                f.write(f"{items[ii][3]} {items[ii][4]}\n")
        tmpout = f"/tmp/lns_out_{seed}.txt"
        r = subprocess.run(
            [os.path.join(HERE, "search"), str(n), str(u), str(rng.randint(1, 10**9)),
             str(node_budget), tmpout, preset],
            capture_output=True, text=True, timeout=600)
        stats[r.returncode] = stats.get(r.returncode, 0) + 1
        tail = r.stderr.strip().splitlines()[-1] if r.stderr.strip() else ""
        print(f"attempt {attempt}: free={len(free)} kept={len(kept)} exit={r.returncode} {tail}", flush=True)
        if r.returncode == 0:
            chk = subprocess.run(["python3", os.path.join(HERE, "check.py"), tmpout],
                                 capture_output=True, text=True)
            print(chk.stdout.strip(), flush=True)
            if chk.returncode == 0:
                subprocess.run(["cp", tmpout, outpath], check=True)
                print(f"LNS SOLUTION -> {outpath} after {attempt} attempts, {time.time()-t0:.0f}s")
                return 0
            print("checker rejected solver output!", chk.stdout, chk.stderr)
            return 1
    print(f"LNS timeout after {attempt} attempts; exit-code stats {stats}")
    return 2


if __name__ == "__main__":
    sys.exit(main())
