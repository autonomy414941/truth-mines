"""Joint colourings: base-q digit class x logarithmic cell.

class(n) = (v_q(n) mod m, n0 mod q^k, floor(log_R n) mod M),  n = q^(v_q n) n0.
Constraints: every (digit pattern, log-cell triple) pair is assumed realisable (a superset of
what integers realise), wildcard digit entries drop out of the clause.
Usage: jointqr.py PROCS OUT a,b,c [qmax] [maxsize]
"""
import sys, json, math, time, itertools, multiprocessing as mp
from fractions import Fraction
import qsys
import check_cert as chk

K = 4
RGRID = [Fraction(n, 20) for n in list(range(22, 60, 2)) + list(range(60, 120, 5)) + list(range(120, 261, 20))]


def joint_clauses(a, b, c, q, m, k, R, M, pats=None):
    if pats is None:
        pats, E = qsys.patterns(a, b, c, q, m, k)
    qk = q ** k
    _, TR = chk.real_realised(a, b, c, R, M)
    dig = set()
    for tr in pats:
        for s in range(m):
            dig.add(tuple(None if t is None else ((t[0] + s) % m) * qk + t[1] for t in tr))
    cl = set()
    for d in dig:
        pos = [i for i in range(3) if d[i] is not None]
        if len(pos) <= 1:
            return None
        for cells in TR:
            ids = frozenset(d[i] * M + cells[i] for i in pos)
            if len(ids) == 1:
                return None
            cl.add(ids)
    return cl


def cls(n, q, m, k, R, M):
    return qsys.cls(n, q, m, k) * M + chk.flog(Fraction(n), R) % M


def brute(a, b, c, q, m, k, R, M, col, N):
    cl = [None] + [col.get(cls(n, q, m, k, R, M), 0) for n in range(1, N + 1)]
    cnt = 0
    for x in range(1, N + 1):
        for y in range(1, N + 1):
            s = a * x + b * y
            if s > c * N:
                break
            if s % c == 0:
                cnt += 1
                assert not (cl[x] == cl[y] == cl[s // c]), (a, b, c, x, y, s // c)
    return cnt


_pat_cache = {}


def attempt(job):
    a, b, c, q, m, k, R, M = job
    key = (a, b, c, q, m, k)
    if key not in _pat_cache:
        _pat_cache.clear()
        _pat_cache[key] = qsys.patterns(a, b, c, q, m, k)[0]
    cl = joint_clauses(a, b, c, q, m, k, R, M, _pat_cache[key])
    if cl is None:
        return job, "trivially-infeasible", 0
    col = qsys.colour([tuple(sorted(t)) for t in cl], K, 150000)
    return job, col, len(cl)


def candidates(a, b, c, qmax, maxsize):
    prs = sorted(set(qsys.factor(a)) | set(qsys.factor(b)) | set(qsys.factor(c)))
    out = []
    for q in range(2, qmax + 1):
        if not set(qsys.factor(q)) <= set(prs):
            continue
        for k in (1, 2):
            for m in (1, 2, 3):
                if q ** qsys.default_E(a, b, c, q, k) > 200000:
                    continue
                for M in (3, 4, 5, 6):
                    if m * q ** k * M <= maxsize:
                        for R in RGRID:
                            out.append((m * q ** k * M, q, m, k, R, M))
    out.sort(key=lambda t: (t[0], t[1], t[2], t[3], t[5], t[4]))
    return [(a, b, c, q, m, k, R, M) for _, q, m, k, R, M in out]


if __name__ == "__main__":
    procs, outf = int(sys.argv[1]), sys.argv[2]
    a, b, c = map(int, sys.argv[3].split(","))
    qmax = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    maxsize = int(sys.argv[5]) if len(sys.argv) > 5 else 400
    cands = candidates(a, b, c, qmax, maxsize)
    print((a, b, c), "candidates", len(cands), flush=True)
    t0 = time.time()
    found = None
    stats = {"trivially-infeasible": 0, "unknown": 0, "unsat": 0}
    with mp.Pool(procs) as pool:
        for i, (job, col, ncl) in enumerate(pool.imap(attempt, cands, chunksize=4)):
            if isinstance(col, dict):
                found = (job, col, ncl)
                pool.terminate()
                break
            stats[col if isinstance(col, str) else "unsat"] += 1
            if i % 200 == 0:
                print("progress", i, job[3:], stats, round(time.time() - t0), flush=True)
    if found:
        (a, b, c, q, m, k, R, M), col, ncl = found
        nsol = brute(a, b, c, q, m, k, R, M, col, 600)
        res = {"abc": [a, b, c], "systems": [["q", q, m, k], ["r", R.numerator, R.denominator, 1, M]],
               "nclauses": ncl, "col": {str(n): v for n, v in sorted(col.items())}, "brute600": nsol,
               "secs": round(time.time() - t0, 1)}
        print("FOUND", res["abc"], res["systems"], "clauses", ncl, "brute600", nsol, flush=True)
    else:
        res = {"abc": [a, b, c], "systems": None, "stats": stats, "tried": len(cands), "qmax": qmax,
               "maxsize": maxsize, "secs": round(time.time() - t0, 1)}
        print("NONE", res, flush=True)
    open(outf, "a").write(json.dumps(res) + "\n")
