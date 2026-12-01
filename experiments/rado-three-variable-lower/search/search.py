"""Search class colourings for a list of triples. Usage:
   search.py MODE PROCS OUT a,b,c a,b,c ...      (or B=12 to take the escape list of filter.py)
MODE: p1 (single prime), r1 (single log system), p2 (two primes), pr (prime x log)."""
import sys, json, time, math, itertools, multiprocessing as mp
import classcol as cc
import filter as flt

K = 4


def primes_of(n):
    return flt.primes_of(n) if n else set()


def rel_primes(a, b, c):
    ps = set()
    for n in (a, b, c, a + b, a - c, b - c, a + b - c):
        if abs(n) > 1:
            ps |= primes_of(n)
    return ps


def p_systems(a, b, c, maxsize, extra=(2, 3, 5, 7)):
    ps = sorted(rel_primes(a, b, c) | set(extra))
    out = []
    for p in ps:
        for k in (1, 2, 3):
            for m in range(1, 9):
                sz = cc.p_size(p, m, k)
                if sz <= maxsize and p <= 31:
                    out.append(("p", p, m, k))
    out.sort(key=lambda S: (cc.sys_size(S), S))
    return out


def r_systems(a, b, c):
    out = []
    for M in range(2, 13):
        for num in range(21, 81):          # R = num/20 from 1.05 to 4
            out.append(("r", num, 20, 1, M))
    return out


import os
BUDGET = int(os.environ.get('BUDGET', 100000))
NTCAP = int(os.environ.get('NTCAP', 400000))
COMPCAP = int(os.environ.get('COMPCAP', 64))


def attempt(a, b, c, systems):
    size, T = cc.product_triples(systems, a, b, c)
    col = cc.colour_classes(size, T, K, BUDGET)
    return size, len(T), col


def small_primes(lo, hi):
    return [p for p in range(lo, hi + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def run(job):
    (a, b, c), mode, maxsize = job
    t0 = time.time()
    tried = 0
    unknown = []
    if mode == "p1":
        cands = [[S] for S in p_systems(a, b, c, maxsize)]
    elif mode == "r1":
        cands = [[S] for S in r_systems(a, b, c)]
    elif mode == "auto":       # cheap pipeline used to certify every triple, lemma-covered or not
        ps = sorted(rel_primes(a, b, c) | {2, 3, 5, 7, 13})
        c1 = [("p", p, m, k) for p in ps for k in (1, 2, 3) for m in range(1, 9)
              if cc.p_size(p, m, k) <= maxsize and p <= 31]
        c1.sort(key=lambda S: (cc.sys_size(S), S))
        c2 = [("r", num, 20, 1, M) for M in (3, 4) for num in list(range(21, 80)) + list(range(80, 400, 5)) + list(range(400, 2001, 50))]
        c3 = [("r", num, 20, 1, M) for M in range(5, 13) for num in range(21, 81)]
        c4 = [("p", p, m, 1) for p in small_primes(11, 61) for m in (1, 2) if p not in ps]
        cands = [[("p", 5, 1, 1)]] + [[S] for S in c1 if cc.sys_size(S) <= 16] + [[S] for S in c2] + \
                [[S] for S in c1 if cc.sys_size(S) > 16] + [[S] for S in c4] + [[S] for S in c3]
    elif mode == "pbig":       # unit part mod p (and v mod m) for all primes up to maxsize
        cands = [[("p", p, m, 1)] for p in small_primes(2, maxsize) for m in (1, 2, 3, 4)
                 if (p - 1) * m <= maxsize]
        cands.sort(key=lambda L: (cc.sys_size(L[0]), L))
    elif mode == "p2":
        ps = p_systems(a, b, c, maxsize)
        cands = [[S1, S2] for S1, S2 in itertools.combinations(ps, 2)
                 if S1[1] != S2[1] and cc.sys_size(S1) * cc.sys_size(S2) <= maxsize]
        cands.sort(key=lambda L: cc.sys_size(L[0]) * cc.sys_size(L[1]))
    elif mode in ("j2", "j2x", "j3"):
        # joint systems: components must be separating (no constant realised triple), otherwise
        # the joint colouring restricts to a valid colouring of the other component alone.
        primes = sorted(primes_of(a) | primes_of(b) | primes_of(c)) if mode != "j2x" else \
            sorted(rel_primes(a, b, c) | {2, 3, 5, 7})
        comps = []
        for p in primes:
            for k in (1, 2, 3, 4):
                for m in range(1, 9):
                    if cc.p_size(p, m, k) <= COMPCAP:
                        S = ("p", p, m, k)
                        T = cc.p_triples((a, b, -c), p, m, k)
                        if not any(x == y == z for x, y, z in T):
                            comps.append((S, len(T)))
        for M in range(3, 9):
            for num in range(22, 81, 2):
                S = ("r", num, 20, 1, M)
                T = cc.r_triples(a, b, c, *S[1:])
                if not any(x == y == z for x, y, z in T):
                    comps.append((S, len(T)))
        r = 3 if mode == "j3" else 2
        cands = []
        for combo in itertools.combinations(comps, r):
            keys = [(S[0], S[1]) if S[0] == "p" else ("r",) for S, _ in combo]
            if len(set(keys)) < r:
                continue
            size = math.prod(cc.sys_size(S) for S, _ in combo)
            nt = math.prod(n for _, n in combo)
            if size <= maxsize and nt <= NTCAP:
                cands.append((nt, size, [S for S, _ in combo]))
        cands.sort()
        print((a, b, c), "components", len(comps), "candidates", len(cands), flush=True)
        cands = [L for _, _, L in cands]
    elif mode == "pr":
        ps = p_systems(a, b, c, maxsize)
        rs = [("r", num, 20, 1, M) for M in range(2, 9) for num in range(22, 81, 2)]
        cands = [[S1, S2] for S1 in ps for S2 in rs if cc.sys_size(S1) * S2[4] <= maxsize]
        cands.sort(key=lambda L: cc.sys_size(L[0]) * L[1][4])
    for systems in cands:
        tried += 1
        size, nt, col = attempt(a, b, c, systems)
        if tried % 50 == 0:
            print((a, b, c), "tried", tried, "last", systems, size, nt, round(time.time() - t0), flush=True)
        if col == "unknown":
            unknown.append(systems)
            continue
        if col is not None:
            n = cc.brute_check(a, b, c, systems, col, 400)
            return {"abc": [a, b, c], "systems": systems, "size": size, "ntriples": nt, "col": col,
                    "tried": tried, "secs": round(time.time() - t0, 1), "brute400": n}
    return {"abc": [a, b, c], "systems": None, "tried": tried, "secs": round(time.time() - t0, 1), "mode": mode,
            "maxsize": maxsize, "unknown": unknown}


if __name__ == "__main__":
    mode, procs, maxsize, outf = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    todo = []
    for arg in sys.argv[5:]:
        if arg.startswith("B="):
            todo += [t for t in flt.triples(int(arg[2:])) if flt.reason(*t) is None]
        elif arg.startswith("ALL="):
            todo += list(flt.triples(int(arg[4:])))
        elif arg.startswith("@"):
            todo += [tuple(map(int, l.split(","))) for l in open(arg[1:]).read().split()]
        else:
            todo.append(tuple(map(int, arg.split(","))))
    with mp.Pool(procs) as pool, open(outf, "a") as f:
        for res in pool.imap_unordered(run, [(t, mode, maxsize) for t in todo], chunksize=1):
            f.write(json.dumps(res) + "\n"); f.flush()
            print(res["abc"], res["systems"], res.get("size"), res["tried"], res["secs"], flush=True)
    print("done", flush=True)
