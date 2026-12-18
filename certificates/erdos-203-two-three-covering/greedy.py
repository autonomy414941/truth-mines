"""Heuristic greedy + local search for a covering of (Z/N)^2 (not a proof).

Usage: greedy.py N D PASSES [M]
  D = 1 for prime-only coverings; D > 1 adds the algebraic events of m = x^D
  (d Z^2 for odd d | D with d | N, and k = 2 mod 4, l = 0 mod 4 when 4 | D) and
  restricts each target t so that -1/t is a D-th power mod p.
  If M is given, a uniform sample of M points replaces the full grid (prime-only).
"""
import sys
from math import gcd

import numpy as np
from sympy import discrete_log, primitive_root

from common import load_table, primes_for_period


def main(n, dexp, passes, sample):
    table = load_table()
    rng = np.random.default_rng(7)
    if sample:
        k = rng.integers(0, n, sample, dtype=np.int64)
        l = rng.integers(0, n, sample, dtype=np.int64)
    else:
        k = np.repeat(np.arange(n, dtype=np.int64), n)
        l = np.tile(np.arange(n, dtype=np.int64), n)
    cov = np.zeros(k.shape, dtype=np.uint16)
    if dexp > 1:
        alg = np.zeros(k.shape, dtype=bool)
        for d in range(3, dexp + 1, 2):
            if dexp % d == 0 and n % d == 0:
                alg |= (k % d == 0) & (l % d == 0)
        if dexp % 4 == 0 and n % 4 == 0:
            alg |= (k % 4 == 2) & (l % 4 == 0)
        cov += alg
    evs = []
    for p, _o2, _o3, m in primes_for_period(table, n):
        g = pow(primitive_root(p), (p - 1) // m, p)
        a, b = discrete_log(p, 2, g) % m, discrete_log(p, 3, g) % m
        allowed = [c for c in range(m)
                   if dexp <= 1 or pow((-pow(pow(g, c, p), -1, p)) % p,
                                       (p - 1) // gcd(dexp, p - 1), p) == 1]
        phi = ((a * (k % m) + b * (l % m)) % m).astype(np.int32)
        evs.append([m, phi, np.array(allowed), None])

    def choose(e):
        cnt = np.bincount(e[1][cov == 0], minlength=e[0])
        return int(e[2][np.argmax(cnt[e[2]])])

    for e in evs:
        e[3] = choose(e)
        cov += e[1] == e[3]
    print("N=%d D=%d S=%.4f greedy uncovered=%.4f" % (
        n, dexp, sum(1 / e[0] for e in evs), (cov == 0).mean()))
    for it in range(passes):
        for e in evs:
            cov -= e[1] == e[3]
            e[3] = choose(e)
            cov += e[1] == e[3]
        print(" pass %d uncovered=%.4f" % (it, (cov == 0).mean()))


if __name__ == "__main__":
    args = list(map(int, sys.argv[1:]))
    main(args[0], args[1], args[2], args[3] if len(args) > 3 else 0)
