#!/usr/bin/env python3
"""Search finite sets A of integers that weakly tile Z but do not tile Z.

A weak tiling is y : Z -> [0, 1] with sum_{a in A} y(n - a) = 1 for all n and
y(0) = 1.  By Li-Shi (arXiv 2611.35390, Corollary 6.2) such y exists iff one exists
with period N_A = lcm of the orders s with Phi_s | A(X).  So weak tiling is one
LP on Z_{N_A}.  Tiling is decided by the Coven-Meyerowitz conditions (T1),
(T2), which characterize tiles when |A| has at most two prime factors.

Usage: search_weak_tiles.py k Dmin Dmax [nmax] [workers]
Prints one JSON line per (k, D) with counts and one per candidate.
"""
import json
import math
import sys
import time
from itertools import combinations
from multiprocessing import Pool

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def totient(n):
    r, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            r -= r // p
        p += 1
    if m > 1:
        r -= r // m
    return r


def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def poly_divmod_int(num, den):
    """Remainder of integer polynomials, low degree first; den monic."""
    num = list(num)
    dd = len(den) - 1
    for i in range(len(num) - 1, dd - 1, -1):
        c = num[i]
        if c:
            for j in range(dd + 1):
                num[i - dd + j] -= c * den[j]
    return num[:dd]


CYC = {}


def cyclotomic(s):
    if s in CYC:
        return CYC[s]
    num = [-1] + [0] * (s - 1) + [1]
    for d in range(1, s):
        if s % d == 0:
            den = cyclotomic(d)
            # exact division
            q = [0] * (len(num) - len(den) + 1)
            r = list(num)
            for i in range(len(r) - 1, len(den) - 2, -1):
                c = r[i]
                if c:
                    q[i - len(den) + 1] = c
                    for j in range(len(den)):
                        r[i - len(den) + 1 + j] -= c * den[j]
            num = q
    CYC[s] = num
    return num


def cyclo_orders(A, orders, zeta):
    """Orders s (from the candidate list) with Phi_s | A(X)."""
    a = np.asarray(A)
    vals = np.abs(np.exp(np.outer(zeta, a)).sum(axis=1))
    out = []
    for s, v in zip(orders, vals):
        if v < 1e-7:
            cnt = [0] * s
            for x in A:
                cnt[x % s] += 1
            if not any(poly_divmod_int(cnt + [0], cyclotomic(s))):
                out.append(s)
    return out


def tiles_cm(A, divs):
    """Coven-Meyerowitz (T1) and (T2)."""
    pp = [s for s in divs if len(factor(s)) == 1]
    prod = 1
    for s in pp:
        prod *= next(iter(factor(s)))
    if prod != len(A):
        return False, "T1"
    dset = set(divs)
    byprime = {}
    for s in pp:
        byprime.setdefault(next(iter(factor(s))), []).append(s)
    primes = sorted(byprime)
    for r in range(2, len(primes) + 1):
        for ps in combinations(primes, r):
            def rec(i, acc):
                if i == len(ps):
                    return acc in dset
                return all(rec(i + 1, acc * s) for s in byprime[ps[i]])
            if not rec(0, 1):
                return False, "T2"
    return True, ""


def weak_tiling_lp(A, N):
    """Feasibility of y >= 0 on Z_N, y(0) = 1, 1_A * y = 1."""
    rows, cols = [], []
    for n in range(N):
        for a in A:
            rows.append(n)
            cols.append((n - a) % N)
    M = coo_matrix((np.ones(len(rows)), (rows, cols)), shape=(N, N)).tocsr()
    bounds = [(0, None)] * N
    zero = {(a - b) % N for a in A for b in A if a != b}
    for d in zero:
        bounds[d] = (0, 0)
    if 0 in zero:
        return None
    bounds[0] = (1, 1)
    res = linprog(np.zeros(N), A_eq=M, b_eq=np.ones(N), bounds=bounds,
                  method="highs")
    if res.status == 0:
        return res.x
    if res.status == 2:
        return None
    raise RuntimeError("LP status %d for %r" % (res.status, A))


def runs(A):
    return 1 + sum(1 for x, y in zip(A, A[1:]) if y != x + 1)


def candidates(k, D):
    for mid in combinations(range(1, D), k - 2):
        A = (0,) + mid + (D,)
        if math.gcd(*A) != 1:
            continue
        R = tuple(sorted(D - x for x in A))
        if R < A:
            continue
        yield A


def work(args):
    k, D, chunk, nmax = args
    orders = [s for s in range(1, 3 * D * D + 3) if totient(s) <= D and s > 1]
    zeta = 2j * np.pi / np.asarray(orders, dtype=float)
    stats = {"sets": 0, "cyclo": 0, "tiles": 0, "noninj": 0, "lp": 0, "weak": 0, "skipped": 0}
    found, skipped = [], []
    for A in chunk:
        stats["sets"] += 1
        divs = cyclo_orders(A, orders, zeta)
        if not divs:
            continue
        stats["cyclo"] += 1
        tile, why = tiles_cm(A, divs)
        if tile:
            stats["tiles"] += 1
            continue
        N = 1
        for s in divs:
            N = N * s // math.gcd(N, s)
        if N > nmax:
            stats["skipped"] += 1
            skipped.append((A, N))
            continue
        if len({x % N for x in A}) < len(A):
            stats["noninj"] += 1
            continue
        stats["lp"] += 1
        y = weak_tiling_lp(A, N)
        if y is not None:
            stats["weak"] += 1
            found.append({"A": A, "N": N, "fail": why, "runs": runs(A),
                          "divs": divs,
                          "support": int((y > 1e-9).sum()),
                          "frac": int(((y > 1e-9) & (y < 1 - 1e-9)).sum())})
    return k, D, stats, found, skipped


def main():
    k, dmin, dmax = map(int, sys.argv[1:4])
    nmax = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
    workers = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    jobs = []
    for D in range(dmin, dmax + 1):
        allA = list(candidates(k, D))
        step = max(1, len(allA) // (4 * workers) + 1)
        for i in range(0, len(allA), step):
            jobs.append((k, D, allA[i:i + step], nmax))
    total = {}
    t0 = time.time()
    with Pool(workers) as pool:
        for k_, D, st, found, skipped in pool.imap_unordered(work, jobs):
            agg = total.setdefault(D, dict.fromkeys(st, 0))
            for key in agg:
                agg[key] += st[key]
            for f in found:
                print(json.dumps({"candidate": f}), flush=True)
            for A, N in skipped:
                print(json.dumps({"skipped": A, "N": N}), flush=True)
    for D in sorted(total):
        print(json.dumps({"k": k, "D": D, **total[D]}), flush=True)
    print(json.dumps({"done": True, "k": k, "D": [dmin, dmax],
                      "seconds": round(time.time() - t0, 1)}), flush=True)


if __name__ == "__main__":
    main()
