"""Find a Collatz-Wielandt certificate for the weighted memory-k transfer matrix on Z^d.

A state is the ordered list (p_1, ..., p_k) of the last k backbone sites relative to the
current site (p_1 is a neighbour of 0).  A step e with e not among the p_i leads to the state
(-e, p_1 - e, ..., p_{k-1} - e) and carries the weight w(A, e)^q with A = {p_1, ..., p_k}.
The matrix is lumped under the lattice symmetries.  Power iteration gives a vector v > 0;
lambda is the exact maximum of (M v)_s / v_s, so M v <= lambda v, and then

    mu^(q-1) >= (2d - 1)^q / lambda        (README, "The bound").

    python3 certificate.py WEIGHTS D K Q OUT.json
writes d, k, q, lambda, the largest multiple mu_lower of 10^-7 with
mu_lower^(q-1) lambda <= (2d - 1)^q, and v.  Check the result with verify.py.
"""
import json
import sys
from fractions import Fraction

import numpy as np
from scipy.sparse import csr_matrix

from verify import canon, fmt, point, points, read, states, step, units


def main():
    wpath, d, k, q, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    weights = {}
    for line in read(wpath).splitlines():
        P, e, u = line.split()
        weights[(points(P), point(e))] = int(u.split("*2^")[0]) ** q
    order = sorted(states(d, k))
    index = {s: i for i, s in enumerate(order)}
    moves = []
    for s in order:
        for e in units(d):
            if e not in s:
                key = canon(s + (e,))
                moves.append((index[s], index[canon(step(s, e))], weights[(key[:-1], key[-1])]))
    n = len(order)
    scale = 1 << (64 * q)
    M = csr_matrix(([c / scale for _, _, c in moves], ([i for i, _, _ in moves], [j for _, j, _ in moves])),
                   shape=(n, n))
    # power iteration on (M + r I) / 2, which has the Perron vector of M and is aperiodic;
    # keep the vector with the smallest Collatz-Wielandt ratio
    v = np.ones(n)
    best_v, best_ratio = v, np.inf
    for _ in range(100000):
        u = M @ v
        ratio = (u / v).max()
        if ratio < best_ratio:
            best_v, best_ratio = v, ratio
        if ratio <= (u / v).min() * (1 + 1e-12):
            break
        v = (u + ratio * v) / 2
        v = v / v.max()
    vi = [int(x * 2 ** 50) + 1 for x in best_v]
    total = [0] * n
    for i, j, c in moves:
        total[i] += c * vi[j]
    lam = max(Fraction(total[i], scale * vi[i]) for i in range(n))
    target = Fraction((2 * d - 1) ** q) / lam
    lo, hi = 0, (2 * d - 1) * 10 ** 7  # the largest t with (t / 10^7)^(q-1) <= target
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lo, hi = (mid, hi) if Fraction(mid, 10 ** 7) ** (q - 1) <= target else (lo, mid - 1)
    mu = Fraction(lo, 10 ** 7)
    json.dump({"d": d, "k": k, "q": q, "lambda": [lam.numerator, lam.denominator], "mu_lower": str(mu),
               "vector": {fmt(s): vi[index[s]] for s in order}}, open(out, "w"), indent=0)
    print(f"d={d} k={k} q={q}: {n} states up to symmetry, lambda = {float(lam):.12f}, mu >= {float(mu):.7f}")


if __name__ == "__main__":
    main()
