#!/usr/bin/env python3
"""LNS for F_{p^2} starters: free bad-cycle items of a best state, repair exactly.

Usage: lnsF.py bestfile seconds node_budget free_target seed out_file
The best file must have header "F q p ca cb u_elem" (searchF/annealF format).
"""
import sys, os, random, subprocess, time

HERE = os.path.dirname(os.path.abspath(__file__))


def build_field(p, ca, cb):
    def dec(e): return (e % p, e // p)
    def enc(a0, a1): return (a0 % p) + p * (a1 % p)
    def add(e, f):
        a0, a1 = dec(e); b0, b1 = dec(f)
        return enc(a0 + b0, a1 + b1)
    def sub(e, f):
        a0, a1 = dec(e); b0, b1 = dec(f)
        return enc(a0 - b0, a1 - b1)
    def mul(e, f):
        a0, a1 = dec(e); b0, b1 = dec(f)
        return enc(a0 * b0 - a1 * b1 * cb, a0 * b1 + a1 * b0 - a1 * b1 * ca)
    def neg(e):
        a0, a1 = dec(e)
        return enc(-a0, -a1)
    return add, sub, mul, neg


def main():
    bestfile = sys.argv[1]
    seconds = float(sys.argv[2]); node_budget = sys.argv[3]
    free_target = int(sys.argv[4]); seed = int(sys.argv[5]); outpath = sys.argv[6]
    rng = random.Random(seed)
    with open(bestfile) as f:
        lines = [ln.split() for ln in f if ln.strip()]
    hdr = lines[0]
    if hdr[0] != "F":
        print("bad header"); return 1
    q, p, ca, cb, uelem = map(int, hdr[1:6])
    reps = [(int(a), int(b)) for a, b in lines[1:]]
    add, sub, mul, neg = build_field(p, ca, cb)
    U = []
    x = 1
    while True:
        U.append(x); x = mul(x, uelem)
        if x == 1: break
    m = len(U)
    vorb = [0] * q; vrep = []
    for v in range(1, q):
        if vorb[v]: continue
        vrep.append(v)
        for t in U: vorb[mul(t, v)] = len(vrep)
    vorb = [c - 1 for c in vorb]
    nv = len(vrep)
    gorb = [0] * q; Drep = []
    for v in range(1, q):
        if gorb[v]: continue
        Drep.append(v)
        for t in U:
            gorb[mul(t, v)] = len(Drep); gorb[neg(mul(t, v))] = len(Drep)
    gorb = [c - 1 for c in gorb]
    ng = len(Drep)
    items = []
    for A in range(nv):
        for B in range(A + 1, nv):
            for k in range(m):
                xx = vrep[A]; yy = mul(U[k], vrep[B])
                items.append((A, B, gorb[sub(xx, yy)], xx, yy))
    byrep = {(x, y): i for i, (A, B, g, x, y) in enumerate(items)}
    sel = [byrep[r] for r in reps]
    # analyze
    INF = q
    pair_item = {}; pairs = []
    for ii in sel:
        A, B, g, xx, yy = items[ii]
        for t in U:
            pr = tuple(sorted((mul(t, xx), mul(t, yy))))
            pairs.append(pr); pair_item[pr] = ii
    p0 = [-1] * (q + 1); p0[0] = INF; p0[INF] = 0
    for (a, b) in pairs:
        p0[a] = b; p0[b] = a
    bad = []
    for d in Drep:
        pd = [-1] * (q + 1); pd[d] = INF; pd[INF] = d
        for (a, b) in pairs:
            xx, yy = add(a, d), add(b, d)
            pd[xx] = yy; pd[yy] = xx
        seen = [False] * (q + 1)
        for s in range(q + 1):
            if seen[s]: continue
            cyc = [s]; seen[s] = True; v = p0[s]
            while v != s:
                seen[v] = True; cyc.append(v); v = pd[v]
                if v != s:
                    seen[v] = True; cyc.append(v); v = p0[v]
            if len(cyc) < q + 1:
                iset = set()
                for v in cyc:
                    w = p0[v]
                    if w != INF and v != INF:
                        iset.add(pair_item[tuple(sorted((v, w)))])
                    w = pd[v]
                    if w != INF and v != INF:
                        iset.add(pair_item[tuple(sorted((sub(v, d), sub(w, d))))])
                bad.append(iset)
    ggroups = {}
    for ii in sel:
        ggroups.setdefault(items[ii][2], []).append(ii)
    dups = [v for v in ggroups.values() if len(v) > 1]
    print(f"best: {len(sel)} items, bad cycles={len(bad)}, dup groups={len(dups)}, m={m} ng={ng}", flush=True)
    t0 = time.time(); attempt = 0; stats = {}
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
                if ii != keep_one: free.add(ii)
        F = free_target + rng.randint(-2, 3)
        pool = [ii for ii in sel if ii not in free]
        rng.shuffle(pool)
        while len(free) < F and pool:
            free.add(pool.pop())
        kept = [ii for ii in sel if ii not in free]
        preset = f"/tmp/lnsF_preset_{seed}.txt"
        with open(preset, "w") as f:
            f.write(f"F {q} {p} {ca} {cb} {uelem}\n")
            for ii in kept:
                f.write(f"{items[ii][3]} {items[ii][4]}\n")
        tmpout = f"/tmp/lnsF_out_{seed}.txt"
        r = subprocess.run([os.path.join(HERE, "searchF"), str(p), str(m),
                            str(rng.randint(1, 10**9)), str(node_budget), tmpout, preset],
                           capture_output=True, text=True, timeout=1200)
        stats[r.returncode] = stats.get(r.returncode, 0) + 1
        tail = r.stderr.strip().splitlines()[-1] if r.stderr.strip() else ""
        print(f"attempt {attempt}: free={len(free)} kept={len(kept)} exit={r.returncode} {tail}", flush=True)
        if r.returncode == 0:
            chk = subprocess.run(["python3", os.path.join(HERE, "checkF.py"), tmpout],
                                 capture_output=True, text=True)
            print(chk.stdout.strip(), flush=True)
            if chk.returncode == 0:
                subprocess.run(["cp", tmpout, outpath], check=True)
                print(f"LNS SOLUTION -> {outpath} after {attempt} attempts, {time.time()-t0:.0f}s")
                return 0
            print("checker rejected solver output!", chk.stdout, chk.stderr)
            return 1
    print(f"LNS timeout after {attempt} attempts; stats {stats}")
    return 2


if __name__ == "__main__":
    sys.exit(main())
