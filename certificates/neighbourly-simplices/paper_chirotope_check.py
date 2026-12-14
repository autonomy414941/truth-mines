"""Check based_family_chirotope.py on a family that exists: the paper's nine simplices.

The hyperplanes F_k = x + p_k y + q_k z + v_k t - h_k of Table 1 and the words of Table 2 of
arXiv:2611.35194 form a based neighbourly family.  This script computes, in exact rational
arithmetic, the determinant signs of their vectors (c, p, q, v, -h) together with H and g,
after an exact perturbation of relative size about 1e-15 that makes every determinant
nonzero (the family's conditions hold with margins far larger), and counts the clauses of
the formula of the paper's code that these signs violate.  It also solves the formula.
A correct encoding gives 0 violated clauses and SAT.

    python3 paper_chirotope_check.py
"""
import itertools
import random
from fractions import Fraction as Q

from pysat.solvers import Solver

from based_family_chirotope import build

P = [14, 5, -212, 40, -89, -47, -27, -71, -52, 26, -187]
QQ = [143, 171, 236, -54, -31, -21, 10, -44, -31, -29, -77]
V = [0, -103, 0, -38, -13, 2, 0, -71, -76, -95, -41]
HH = [38, 4, 18, 24, 41, 39, 37, -1, 1, 3, 5]
SIDES = ["+8,-9,-10,-11", "-5,+6,+7,+11", "+3,+4,-7,+11", "-2,-4,-7,+10", "+2,-3,-7,+11",
         "+1,-6,+7,+9", "-1,+9,-10,-11", "-1,+2,+10,-11", "-1,-6,+7,+11"]


def det(M):
    M = [row[:] for row in M]
    n, sign, d = len(M), 1, Q(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Q(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            sign = -sign
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return sign * d


def main():
    rows = []
    for s in SIDES:
        w = ["*"] * 11
        for x in s.split(","):
            w[abs(int(x)) - 1] = "1" if int(x) > 0 else "0"
        rows.append("".join(w))
    cnf, n, kinds = build(rows)
    vectors = [[Q(1), Q(P[k]), Q(QQ[k]), Q(V[k]), Q(-HH[k])] for k in range(11)]
    vectors += [[Q(0), Q(0), Q(0), Q(1), Q(0)], [Q(0), Q(0), Q(0), Q(0), Q(1)]]
    if n != len(vectors):
        raise RuntimeError(f"hyperplane count mismatch: {n} != {len(vectors)}")
    rnd = random.Random(1)
    big = max(abs(v) for a in vectors for v in a)
    vectors = [[v + Q(rnd.randint(-10 ** 6, 10 ** 6), 10 ** 21) * big for v in a] for a in vectors]
    sign = {}
    for var, t in enumerate(itertools.combinations(range(n), 5), start=1):
        d = det([vectors[e] for e in t])
        if d == 0:
            raise RuntimeError(f"degenerate 5x5 determinant at {t}")
        sign[var] = d > 0
    if not sign[1]:
        sign = {v: not b for v, b in sign.items()}
    total_bad = 0
    for kind, (lo, hi) in kinds.items():
        bad = sum(1 for cl in cnf.clauses[lo:hi] if not any(sign[abs(l)] == (l > 0) for l in cl))
        print(f"{kind}: {hi - lo} clauses, {bad} violated")
        total_bad += bad
    if total_bad != 0:
        raise RuntimeError(f"paper 9-simplex determinant signs violated {total_bad} clauses")
    with Solver(name="cadical195", bootstrap_with=cnf.clauses) as s:
        sat = s.solve()
        print("formula of the paper's code:", "SAT" if sat else "UNSAT")
        if not sat:
            raise RuntimeError("formula of the paper's realisable 9-simplex code was UNSAT")


if __name__ == "__main__":
    main()
