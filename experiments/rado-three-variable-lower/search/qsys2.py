"""Digit classes in base q with a residue modulus L (q | L): class(n) = (j mod m, n0 mod L),
n = q^j n0, q does not divide n0.

Exact set of realised class triples for a x + b y = c z. Write x = q^jx x0 etc. After dividing
by q^min(j) one of the j is 0. With A = a q^jx, B = b q^jy, C = c q^jz and g = gcd(A, B, C):
integers x0 = r1, y0 = r2, z0 = r3 (mod L) with A x0 + B y0 = C z0 exist iff
A r1 + B r2 = C r3 (mod L g)   [substitute x0 = r1 + L s, ...: A s + B t - C u ranges over g Z],
and they can be taken positive (the solution plane meets the open positive octant, and solutions
with prescribed residues form a full-rank sublattice coset of it).
The condition and j mod m depend on j only through j for j < J0 and j mod P beyond (see levels()).
"""
import sys, json, math, time, itertools
import numpy as np


def factor(n):
    out = {}; d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1; n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def levels(a, b, c, q, L, m):
    """j values to enumerate: [0, J0 + P) where for j >= J0 the pair (q^j mod W, j mod m) and the
    capped valuations min(v_p(q^j), v_p(W)) are periodic with period P; W = L*a*b*c bounds L*g."""
    W = L * a * b * c
    Wq = 1
    for p in factor(q):
        while (W // Wq) % p == 0:
            Wq *= p
    Wr = W // Wq
    J0 = 0
    while pow(q, J0, Wq) != 0 % Wq:
        J0 += 1
    per = 1
    if Wr > 1:
        while pow(q, per, Wr) != 1:
            per += 1
    P = per * m // math.gcd(per, m)
    return J0 + P


def clauses(a, b, c, q, L, m, maxcl=40_000_000):
    """np.array of unique sorted id triples (ids = (j mod m)*L + r); None if a constant triple exists."""
    assert L % q == 0
    J = levels(a, b, c, q, L, m)
    res = np.arange(L, dtype=np.int64)
    ok = res[res % q != 0]
    r1 = np.repeat(ok, len(ok)); r2 = np.tile(ok, len(ok))
    chunks = []
    total = 0
    for jx, jy, jz in itertools.product(range(J), repeat=3):
        if min(jx, jy, jz) != 0:
            continue
        A, B, C = a * q ** jx, b * q ** jy, c * q ** jz
        g = math.gcd(math.gcd(A, B), C)
        Mod = L * g
        h = math.gcd(C, Mod)
        s = (A % Mod * r1 + B % Mod * r2) % Mod
        sel = s % h == 0
        if not sel.any():
            continue
        s1, x1, y1 = s[sel] // h, r1[sel], r2[sel]
        Mh = Mod // h
        inv = pow((C // h) % Mh, -1, Mh) if Mh > 1 else 0
        z0 = (s1 * inv) % Mh if Mh > 1 else np.zeros_like(s1)
        step = math.gcd(Mh, L)
        for i in range(L // step):
            z = (z0 + i * step) % L
            good = z % q != 0
            if not good.any():
                continue
            xs, ys, zs = x1[good], y1[good], z[good]
            for sh in range(m):
                ids = np.stack([((jx + sh) % m) * L + xs, ((jy + sh) % m) * L + ys, ((jz + sh) % m) * L + zs], axis=1)
                ids.sort(axis=1)
                if (ids[:, 0] == ids[:, 2]).any():
                    return None
                key = (ids[:, 0] * (m * L) + ids[:, 1]) * (m * L) + ids[:, 2]
                chunks.append(np.unique(key))
                total += len(chunks[-1])
        if total > 3 * maxcl:
            chunks = [np.unique(np.concatenate(chunks))]; total = len(chunks[0])
            if total > maxcl:
                return "too-many"
    key = np.unique(np.concatenate(chunks))
    if len(key) > maxcl:
        return "too-many"
    n = m * L
    return np.stack([key // (n * n), (key // n) % n, key % n], axis=1)


def cls(n, q, L, m):
    j = 0
    while n % q == 0:
        n //= q; j += 1
    return (j % m) * L + n % L


def colour(cl, K=4, budget=300000):
    from pysat.solvers import Cadical153
    used = np.unique(cl)
    idx = {int(x): i for i, x in enumerate(used)}
    with Cadical153() as s:
        for i in range(len(used)):
            s.add_clause([i * K + c + 1 for c in range(K)])
        s.add_clause([1])
        for x, y, z in cl.tolist():
            t = {idx[x], idx[y], idx[z]}
            for c in range(K):
                s.add_clause([-(i * K + c + 1) for i in t])
        s.conf_budget(budget)
        r = s.solve_limited(expect_interrupt=False)
        if r is None:
            return "unknown"
        if not r:
            return None
        model = set(l for l in s.get_model() if l > 0)
        return {int(x): next(c for c in range(K) if i * K + c + 1 in model) for x, i in idx.items()}


def brute(a, b, c, q, L, m, col, N):
    top = N
    cl = [None] + [col.get(cls(n, q, L, m), -1) for n in range(1, top + 1)]
    cnt = 0
    for x in range(1, N + 1):
        for y in range(1, N + 1):
            s = a * x + b * y
            if s > c * N:
                break
            if s % c == 0:
                z = s // c
                cnt += 1
                assert cl[x] >= 0 and cl[y] >= 0 and cl[z] >= 0, ("class without colour", x, y, z)
                assert not (cl[x] == cl[y] == cl[z]), (a, b, c, x, y, z)
    return cnt


def run(job):
    a, b, c, q, L, m = job
    t0 = time.time()
    cl = clauses(a, b, c, q, L, m)
    if cl is None:
        return job, "constant-triple", 0, round(time.time() - t0, 1)
    if isinstance(cl, str):
        return job, cl, 0, round(time.time() - t0, 1)
    col = colour(cl)
    return job, col, len(cl), round(time.time() - t0, 1)


if __name__ == "__main__":
    import multiprocessing as mp
    procs, outf = int(sys.argv[1]), sys.argv[2]
    a, b, c = map(int, sys.argv[3].split(","))
    maxsize = int(sys.argv[4])
    qmax = int(sys.argv[5])
    prs = set(factor(a)) | set(factor(b)) | set(factor(c))
    extra = set(map(int, sys.argv[6].split(","))) if len(sys.argv) > 6 else set()
    prs |= extra
    cands = []
    for q in range(2, qmax + 1):
        if not set(factor(q)) <= prs:
            continue
        for mult in range(1, maxsize // q + 1):
            L = q * mult
            if not set(factor(mult)) <= prs:
                continue
            for m in (1, 2, 3, 4):
                if L * m <= maxsize:
                    cands.append((L * m, a, b, c, q, L, m))
    cands.sort()
    cands = [t[1:] for t in cands]
    print((a, b, c), "candidates", len(cands), flush=True)
    stats = {}
    found = None
    t0 = time.time()
    with mp.Pool(procs) as pool:
        for i, (job, col, ncl, secs) in enumerate(pool.imap(run, cands, chunksize=1)):
            if isinstance(col, dict):
                found = (job, col, ncl); pool.terminate(); break
            key = col if isinstance(col, str) else "unsat"
            stats[key] = stats.get(key, 0) + 1
            if key != "constant-triple" or i % 50 == 0:
                print("progress", i, job[3:], key, ncl, secs, stats, round(time.time() - t0), flush=True)
    if found:
        (a, b, c, q, L, m), col, ncl = found
        nsol = brute(a, b, c, q, L, m, col, 1500)
        res = {"abc": [a, b, c], "systems": [["qL", q, L, m]], "nclauses": ncl,
               "col": {str(k): v for k, v in sorted(col.items())}, "brute1500": nsol}
        print("FOUND", [a, b, c], res["systems"], "clauses", ncl, "brute1500", nsol, flush=True)
    else:
        res = {"abc": [a, b, c], "systems": None, "mode": "qsys2", "stats": stats, "maxsize": maxsize, "qmax": qmax}
        print("NONE", res, flush=True)
    open(outf, "a").write(json.dumps(res) + "\n")
