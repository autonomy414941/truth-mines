"""Optional second check by exact linear feasibility in the original pairs.

Requires sympy and z3-solver. Uses the matrix data of verify_thirteen only.
Tests the open triangles by direct inequalities with integer translations.
"""

from itertools import combinations
from math import gcd, prod
import sys

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
import z3

from verify_thirteen import SURFACES


def test(w, h, n, m, omit):
    q = z3.Reals("q0 q1 q2 q3")
    v = z3.Reals(" ".join("v%d" % i for i in range(12)))
    solver = z3.SolverFor("QF_LRA")
    for t in q:
        solver.add(t >= 0, t < n)
    for j in range(12):
        # An unrestricted q can be reduced to this box since h is integral.
        col = [r[j] for r in h]
        s = m*w[j] + sum(a*t for a, t in zip(col, q))
        lo = (m*w[j])//n + sum(min(x, 0) for x in col)
        hi = (m*w[j])//n + sum(max(x, 0) for x in col)
        solver.add(z3.Or([s == n*i+v[j] for i in range(lo, hi+1)]))
    for j in range(6):
        x, y = v[2*j:2*j+2]
        if j in omit:
            solver.add(x == 0, y == 0)
        else:
            solver.add(x > 0, y > 0, x+y < n)
    status = solver.check()
    if status != z3.unsat:
        raise ArithmeticError(m, omit, status,
                              solver.model() if status == z3.sat else "unknown")


def verify(i):
    w, *h = SURFACES[i-1]
    n = 26 if 46 <= i <= 50 else 13
    # Compute the index of the restricted character from Smith divisors.
    H = Matrix(h)
    ext = H.col_join(Matrix([w]))
    a = [int(abs(x)) for x in smith_normal_form(H, domain=ZZ).diagonal()]
    b = [int(abs(x)) for x in smith_normal_form(ext, domain=ZZ).diagonal()]
    if len(a) != 4 or prod(a) != 1:
        raise ArithmeticError(i, "not saturated", a)
    order = n // gcd(n, prod(b))
    if order != (13 if i <= 19 else 2 if 46 <= i <= 50 else 1):
        raise ArithmeticError(i, "unexpected order", order)
    shifts = range(1, order) if order > 1 else (0,)
    count = 0
    for k in range(7):
        for omit in combinations(range(6), k):
            columns = [2*j+t for j in omit for t in range(2)]
            r = H[:, columns].rank()
            if r < k-2:
                raise ArithmeticError(i, omit, "dimension")
            if r == k:
                for m in shifts:
                    test(w, h, n, m, omit)
                    count += 1
    print(i, n, order, count, flush=True)


if __name__ == "__main__":
    for idx in (map(int, sys.argv[1:]) if len(sys.argv) > 1 else range(1, 52)):
        verify(idx)
