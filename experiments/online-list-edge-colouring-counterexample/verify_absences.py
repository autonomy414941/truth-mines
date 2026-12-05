"""Schauz's on-line t-avoiding chromatic index (Definition 3.1 of "The tournament scheduling problem with
absences", arXiv:1509.00488) for K_4, K_{3,3}, the prism and G8.

G is on-line t-avoiding edge m-colourable if E is empty, or m > 0 and for every set U of vertices with t > 0
(the players absent from the next round) there is a matching F of G - U such that G - F is on-line
(t - 1_U)-avoiding edge (m-1)-colourable.  Removing more edges never hurts, so F ranges over maximal matchings.
Conjecture 3.2 there predicts chi^t_OL(G) = chi'(G) + 2t.

Checks: chi^t_OL = 3 + 2t for t = 0, 1 on all four graphs.  With --t2 also t = 2 (about ten minutes for G8).
Run: python3 -E -B -O verify_absences.py [--t2]"""

import itertools
import sys
from functools import lru_cache

G8 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 6), (6, 7), (5, 7)]
K4 = list(itertools.combinations(range(4), 2))
K33 = [(i, 3 + j) for i in range(3) for j in range(3)]
PRISM = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]


def fail(message):
    raise RuntimeError(message)


def avoiding_index(n, E, t0, mmax=12):
    ne = len(E)

    def maximal_matchings(rem, U):
        es = [i for i in range(ne) if rem >> i & 1 and not (set(E[i]) & U)]
        out = []
        def rec(k, used, F):
            if k == len(es):
                if all(set(E[i]) & used for i in es if not F >> i & 1):
                    out.append(F)
                return
            a, b = E[es[k]]
            if a not in used and b not in used:
                rec(k + 1, used | {a, b}, F | 1 << es[k])
            rec(k + 1, used, F)
        rec(0, frozenset(), 0)
        return out

    @lru_cache(maxsize=None)
    def ok(rem, t, m):
        if rem == 0:
            return True
        if m == 0:
            return False
        supp = [v for v in range(n) if t[v] > 0]
        for r in range(len(supp) + 1):
            for U in itertools.combinations(supp, r):
                Us = set(U)
                t2 = tuple(t[v] - (1 if v in Us else 0) for v in range(n))
                if not any(ok(rem & ~F, t2, m - 1) for F in maximal_matchings(rem, Us)):
                    return False
        return True

    for m in range(mmax + 1):
        if ok((1 << ne) - 1, tuple(t0), m):
            return m
    return None


def main():
    ts = (0, 1, 2) if "--t2" in sys.argv[1:] else (0, 1)
    for name, n, E in (("K_4", 4, K4), ("K_{3,3}", 6, K33), ("prism", 6, PRISM), ("G8", 8, G8)):
        for t in ts:
            if t == 2 and name != "G8":
                continue
            value = avoiding_index(n, E, [t] * n)
            if value != 3 + 2 * t:
                fail("%s: chi^%d_OL = %s, conjectured %d" % (name, t, value, 3 + 2 * t))
            print("%s: chi^%d_OL = %d = chi' + 2t" % (name, t, value))
    print("all checks passed")


if __name__ == "__main__":
    main()
