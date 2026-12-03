"""Find a Collatz-Wielandt certificate for the weighted memory-k transfer matrix.

A state is the ordered list (p_1, ..., p_k) of the last k backbone sites relative to the
current site (p_1 is a neighbour of 0).  A step e with e not among the p_i leads to the state
(-e, p_1 - e, ..., p_{k-1} - e) and carries the weight w(A, e)^q with A = {p_1, ..., p_k}.
The matrix is lumped under the 48 lattice symmetries.  Power iteration gives a vector v > 0;
lambda is the exact maximum of (M v)_s / v_s, so M v <= lambda v, and then

    mu^(q-1) >= 5^q / lambda        (README, "The bound").

    python3 certificate.py WEIGHTS K Q OUT.json
writes k, q, lambda, the largest multiple mu_lower of 10^-7 with mu_lower^(q-1) lambda <= 5^q,
and v.  Check the result with verify.py.
"""
import json
import sys
from fractions import Fraction

import numpy as np
from scipy.sparse import csr_matrix

from verify import UNIT, pair_key, point, points, read, state_key, states


def main():
    wpath, k, q, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    weights = {}
    for line in read(wpath).splitlines():
        A, e, u = line.split()
        weights[(points(A), point(e))] = int(u.split("*2^")[0])
    order = sorted(states(k))
    index = {s: i for i, s in enumerate(order)}
    moves = []
    for s in order:
        for e in UNIT:
            if e not in s:
                t = state_key(((-e[0], -e[1], -e[2]),) + tuple((p[0] - e[0], p[1] - e[1], p[2] - e[2]) for p in s[:-1]))
                moves.append((index[s], index[t], weights[pair_key(s, e)] ** q))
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
    target = Fraction(5 ** q) / lam
    lo, hi = Fraction(4), Fraction(5)
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if mid ** (q - 1) <= target else (lo, mid)
    mu = Fraction(int(lo * 10 ** 7), 10 ** 7)
    json.dump({"k": k, "q": q, "lambda": [lam.numerator, lam.denominator], "mu_lower": str(mu),
               "vector": {";".join(",".join(map(str, p)) for p in s): vi[index[s]] for s in order}},
              open(out, "w"), indent=0)
    print(f"k={k} q={q}: {n} states up to symmetry, lambda = {float(lam):.12f}, mu >= {float(mu):.7f}")


if __name__ == "__main__":
    main()
