#!/usr/bin/env python3
"""Weak tiling as a linear program on divisor classes of Z_N, N = p^a q^b.

Averaging a weak tiling over the unit group keeps it a weak tiling, so A
weakly tiles Z_N iff some class function y >= 0 with y(0) = 1 and Fourier
support in {1} u S (S = orders s | N with Phi_s | A(X)) has
yhat(trivial) = N/|A|.  This depends only on (|A|, S).

For each S and each k divisible by the Gauss bound prod_{p^i in S} p, test
feasibility and report pairs that violate (T1) or (T2).
Usage: divisor_lp.py p q amax bmax
"""
import itertools
import json
import sys

import numpy as np
from scipy.optimize import linprog


def ram(p, m, i, e):
    """Ramanujan sum c_{p^i}(n) for v_p(n) = e (e = m means n = 0 in Z_{p^m})."""
    if i == 0:
        return 1
    if i <= e:
        return p ** i - p ** (i - 1)
    if i == e + 1:
        return -p ** (i - 1)
    return 0


def feasible(p, q, a, b, S, k):
    N = p ** a * q ** b
    orders = [(0, 0)] + sorted(S)
    classes = [(e1, e2) for e1 in range(a + 1) for e2 in range(b + 1)]
    C = np.array([[ram(p, a, i, e1) * ram(q, b, j, e2) for (i, j) in orders]
                  for (e1, e2) in classes], dtype=float) / N
    top = classes.index((a, b))
    n = len(orders)
    # y = C @ beta; beta[0] = N/k fixed; y >= 0; y[top] = 1
    bounds = [(N / k, N / k)] + [(None, None)] * (n - 1)
    res = linprog(np.zeros(n), A_ub=-C, b_ub=np.zeros(len(classes)),
                  A_eq=C[top:top + 1], b_eq=[1.0], bounds=bounds,
                  method="highs")
    return res.status == 0, (res.x.tolist() if res.status == 0 else None)


def main():
    p, q, amax, bmax = map(int, sys.argv[1:5])
    found = 0
    for a in range(1, amax + 1):
        for b in range(1, bmax + 1):
            N = p ** a * q ** b
            nonzero = [(i, j) for i in range(a + 1) for j in range(b + 1)
                       if (i, j) != (0, 0)]
            for r in range(len(nonzero) + 1):
                for S in itertools.combinations(nonzero, r):
                    S = set(S)
                    # use the full exponents only (orders must reach a and b)
                    if not any(i == a for i, _ in S) or not any(j == b for _, j in S):
                        continue
                    gauss = p ** sum(1 for i, j in S if j == 0) * \
                        q ** sum(1 for i, j in S if i == 0)
                    t2 = all((i, j) in S for (i, x) in S if x == 0 for (y, j) in S if y == 0)
                    for k in range(gauss, N + 1, gauss):
                        if k == gauss and t2:
                            continue
                        ok, beta = feasible(p, q, a, b, S, k)
                        if ok:
                            found += 1
                            print(json.dumps({"p": p, "q": q, "a": a, "b": b,
                                              "S": sorted(S), "k": k,
                                              "T1": k == gauss, "T2": t2}),
                                  flush=True)
    print(json.dumps({"done": True, "violations": found}))


if __name__ == "__main__":
    main()
