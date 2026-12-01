"""Joint colourings: p-adic class x fine logarithmic cell (both components separating).
class(n) = ((v_p n mod m, unit mod p^k), floor(log_R n) mod M), R^M = Lambda.
Usage: jointpl.py PROCS OUT a,b,c [maxpsize] [Ms]
"""
import sys, json, math, time, multiprocessing as mp
from fractions import Fraction
import classcol as cc
import qsys, rfine
import check_cert as chk

K = 4


def attempt(job):
    a, b, c, S, Rn, Rd, M = job
    R = Fraction(Rn, Rd)
    TL = rfine.cells_float(a, b, c, float(R), M)
    if any(x == y == z for x, y, z in TL):
        return job, "log-not-separating", 0
    TP = cc.p_triples((a, b, -c), *S[1:])
    cl = set()
    for (p1, p2, p3) in TP:
        for (l1, l2, l3) in TL:
            ids = frozenset((p1 * M + l1, p2 * M + l2, p3 * M + l3))
            cl.add(ids)
    col = qsys.colour([tuple(sorted(t)) for t in cl], K, 200000)
    return job, col, len(cl)


def separating_p(a, b, c, maxsize):
    out = []
    for p in sorted(set(qsys.factor(a)) | set(qsys.factor(b)) | set(qsys.factor(c)) | {2, 3, 5}):
        for k in (1, 2, 3):
            for m in range(1, 7):
                if cc.p_size(p, m, k) <= maxsize:
                    T = cc.p_triples((a, b, -c), p, m, k)
                    if not any(x == y == z for x, y, z in T):
                        out.append((len(T), ("p", p, m, k)))
    out.sort()
    return [S for _, S in out]


if __name__ == "__main__":
    procs, outf = int(sys.argv[1]), sys.argv[2]
    a, b, c = map(int, sys.argv[3].split(","))
    maxp = int(sys.argv[4]) if len(sys.argv) > 4 else 24
    Ms = list(map(int, sys.argv[5].split(","))) if len(sys.argv) > 5 else [16, 24, 32, 48]
    ps = separating_p(a, b, c, maxp)
    logs = []
    for M in Ms:
        lam = 3.0
        while lam < 400:
            lam *= 1.05
            R = Fraction(round(lam ** (1.0 / M) * 2000), 2000)
            TL = rfine.cells_float(a, b, c, float(R), M)
            if not any(x == y == z for x, y, z in TL):
                logs.append((R.numerator, R.denominator, M))
    print((a, b, c), "separating p-systems", ps, "separating log systems", len(logs), logs[:5], flush=True)
    cands = [(a, b, c, S, Rn, Rd, M) for (Rn, Rd, M) in logs for S in ps]
    cands.sort(key=lambda t: (t[6] * cc.sys_size(t[3]), t[6]))
    t0 = time.time()
    found = None
    stats = {"unknown": 0, "unsat": 0, "log-not-separating": 0}
    with mp.Pool(procs) as pool:
        for i, (job, col, ncl) in enumerate(pool.imap(attempt, cands, chunksize=1)):
            if isinstance(col, dict):
                found = (job, col, ncl)
                pool.terminate()
                break
            stats[col if isinstance(col, str) else "unsat"] += 1
            if i % 20 == 0:
                print("progress", i, len(cands), job[3:], ncl, stats, round(time.time() - t0), flush=True)
    if found:
        (a, b, c, S, Rn, Rd, M), col, ncl = found
        size = cc.sys_size(S) * M
        full = [col.get(i, 0) for i in range(size)]
        res = {"abc": [a, b, c], "systems": [list(S), ["r", Rn, Rd, 1, M]], "col": full, "nclauses": ncl,
               "secs": round(time.time() - t0, 1)}
        print("FOUND", res["abc"], res["systems"], ncl, flush=True)
    else:
        res = {"abc": [a, b, c], "systems": None, "stats": stats, "tried": len(cands), "secs": round(time.time() - t0, 1),
               "mode": "jointpl", "ps": ps, "nlogs": len(logs)}
        print("NONE", res, flush=True)
    open(outf, "a").write(json.dumps(res) + "\n")
