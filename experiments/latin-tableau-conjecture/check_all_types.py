"""For small two-part shapes and EVERY partition mu of |lambda|, check that
  (dominance mu <= delta) == (cut conditions C0..C5) == (count flow feasible),
build a tableau for every feasible mu with the block construction and verify it,
and (for the smallest shapes) confirm with SAT that infeasible mu really have
no tableau and feasible ones do.
Usage: check_all_types.py NMAX NSAT"""
import sys
from common import two_part, cds, dominates, partitions, check_tableau
from twopart import conditions, count_flow, build
from sat_tableau import sat_find

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20
NSAT = int(sys.argv[2]) if len(sys.argv) > 2 else 10

shapes = types = built = sat_runs = 0
for a in range(2, NMAX + 1):
    for b in range(1, a):
        for p in range(1, NMAX + 1):
            for q in range(1, NMAX + 1):
                N = p * a + q * b
                if N > NMAX:
                    continue
                lam = two_part(a, b, p, q)
                d = cds(lam)
                shapes += 1
                for mu in partitions(N):
                    dom = dominates(d, mu)
                    cond = all(conditions(a, b, p, q, mu).values())
                    fl = count_flow(a, b, p, q, mu) is not None
                    assert dom == cond == fl, (a, b, p, q, mu, dom, cond, fl)
                    types += 1
                    if fl:
                        T = build(a, b, p, q, mu)
                        ok, msg = check_tableau(lam, T, mu)
                        assert ok, (a, b, p, q, mu, msg)
                        built += 1
                    if N <= NSAT:
                        S = sat_find(lam, mu)
                        assert (S is not None) == dom, (a, b, p, q, mu, 'SAT disagrees')
                        if S is not None:
                            assert check_tableau(lam, S, mu)[0]
                        sat_runs += 1
print("two-part shapes with |lambda| <= %d: %d shapes, %d (shape, type) pairs;"
      " dominance == cut conditions == flow feasibility on all;"
      " %d tableaux built and verified; %d SAT cross-checks (|lambda| <= %d) agree"
      % (NMAX, shapes, types, built, sat_runs, NSAT))
