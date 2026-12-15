"""Check family_chirotope.py on a family that exists: the paper's 18 simplices.

Remark 4.5 of arXiv:2611.35194 maps the nine based simplices P_i of Table 2 by
A(x, y, z, t) = (x, Ly, z, t) and B(x, y, z, t) = (Ly, x, z, -t) with L = 100000, and the 18
images are pairwise neighbourly.  The form F_k = x + p_k y + q_k z + v_k t - h_k of Table 1
becomes x + (p_k / L) y + q_k z + v_k t - h_k on A(P_i) and (p_k / L) x + y + q_k z - v_k t - h_k
on B(P_j), and t >= 0 becomes t >= 0 on A(P_i) and t <= 0 on B(P_j).  The code is D(W): the base
column, then the eleven positions of the A side, then the eleven of the B side.

The script computes the determinant signs of these hyperplanes in exact arithmetic, after an
exact perturbation of relative size about 1e-30 that makes every determinant nonzero, and
counts the clauses and three-term relations of the family's formula that they violate.
A correct encoding gives 0 and 0.

    python3 paper_family_chirotope_check.py
"""
import itertools
import random
from fractions import Fraction as Q
from math import comb

import numpy as np

from family_chirotope import Formula
from paper_chirotope_check import HH, P, QQ, SIDES, V, det

L = Q(100000)


def main():
    rows = []
    for half in (1, 0):
        for s in SIDES:
            w = ["*"] * 23
            w[0] = str(half)
            for x in s.split(","):
                w[(1 if half else 12) + abs(int(x)) - 1] = "1" if int(x) > 0 else "0"
            rows.append("".join(w))
    vectors = [[Q(0), Q(0), Q(0), Q(1), Q(0)]]
    vectors += [[Q(1), Q(P[k]) / L, Q(QQ[k]), Q(V[k]), Q(-HH[k])] for k in range(11)]
    vectors += [[Q(P[k]) / L, Q(1), Q(QQ[k]), Q(-V[k]), Q(-HH[k])] for k in range(11)]
    vectors += [[Q(0), Q(0), Q(0), Q(0), Q(1)]]
    rnd = random.Random(7)
    vectors = [[x + Q(rnd.randint(-10 ** 6, 10 ** 6), 10 ** 30) for x in a] for a in vectors]
    f = Formula(rows)
    if f.n != len(vectors):
        raise RuntimeError(f"hyperplane count mismatch: {f.n} != {len(vectors)}")
    signs = np.zeros(f.nvar, dtype=np.int64)
    for t in itertools.combinations(range(f.n), 5):
        d = det([vectors[e] for e in t])
        if d == 0:
            raise RuntimeError(f"degenerate 5x5 determinant at {t}")
        signs[sum(comb(c, r + 1) for r, c in enumerate(t))] = 1 if d > 0 else -1
    if signs[0] < 0:
        signs = -signs
    bad = sum(1 for cl in f.clauses if not any((signs[abs(l) - 1] > 0) == (l > 0) for l in cl))
    bad_rel = len(f.violated_relations(signs))
    print(f"clauses: {len(f.clauses)}, {bad} violated")
    print(f"three-term relations: {f.relations}, {bad_rel} violated")
    if bad != 0 or bad_rel != 0:
        raise RuntimeError(f"paper 18-simplex determinant signs violated {bad} clauses and {bad_rel} relations")


if __name__ == "__main__":
    main()
