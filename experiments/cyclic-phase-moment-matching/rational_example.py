#!/usr/bin/env python3
"""Exact rational moment check for phase-type (CTMC absorption-time) laws."""
import sys
from fractions import Fraction as F
from math import factorial


class CheckFailed(Exception):
    pass


def solve(A, b):
    """Gauss-Jordan elimination over Fractions; returns x with A x = b."""
    n = len(A)
    M = [[F(x) for x in row] + [F(y)] for row, y in zip(A, b)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            raise CheckFailed("singular sub-generator")
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def chain(means, cont, back=0):
    """Phase i -> i+1 w.p. cont[i]; last phase -> phase 1 w.p. back; else absorb."""
    n = len(means)
    if len(cont) != n - 1:
        raise CheckFailed("need one continuation probability per inner transition")
    for p in list(cont) + [back]:
        if not 0 <= F(p) <= 1:
            raise CheckFailed(f"bad probability {p}")
    T = [[F(0)] * n for _ in range(n)]
    for i, m in enumerate(means):
        T[i][i] = -1 / F(m)
        if i + 1 < n:
            T[i][i + 1] = F(cont[i]) / F(m)
    T[n - 1][0] += F(back) / F(means[-1])
    return T


def moments(T, k_max=3):
    """E[X^k] = k! * alpha (-T)^{-k} 1 with alpha = e_1 (no atom at zero)."""
    n = len(T)
    alpha = [F(1)] + [F(0)] * (n - 1)
    negT = [[-x for x in row] for row in T]
    v, out = [F(1)] * n, []
    for k in range(1, k_max + 1):
        v = solve(negT, v)
        out.append(factorial(k) * sum(a * x for a, x in zip(alpha, v)))
    return tuple(out)


def show(t):
    return "(" + ", ".join(str(x) for x in t) + ")"


def check(msg, cond):
    if not cond:
        raise CheckFailed(msg)


TARGET = (F(4), F(24), F(200))
FOUR_MEANS = [F(116, 43), F(1, 2), F(1, 2), F(1, 2)]


def main():
    check("single unit-rate phase", moments(chain([1], [])) == (1, 2, 6))
    three = moments(chain([1, 1, 1], [1, 1], back=F(1, 4)))
    four = moments(chain(FOUR_MEANS, [F(128, 129), 1, F(5, 8)]))
    hypo = moments(chain([F(8, 3), F(2, 3), F(2, 3)], [1, 1]))
    no_loop = moments(chain([1, 1, 1], [1, 1]))
    half = moments(chain(FOUR_MEANS, [F(128, 129), 1, F(1, 2)]))

    check(f"three-state moments {show(three)} != (4, 24, 200)", three == TARGET)
    check(f"four-state moments {show(four)} != (4, 24, 200)", four == TARGET)
    check(f"hypoexp first two {show(hypo[:2])} != (4, 24)", hypo[:2] == TARGET[:2])
    check(f"hypoexp third {hypo[2]} != 1792/9", hypo[2] == F(1792, 9))
    check(f"no-loop perturbation unexpectedly matches: {show(no_loop)}", no_loop != TARGET)
    check(f"last-prob 1/2 perturbation unexpectedly matches: {show(half)}", half != TARGET)

    for name, t in [("three-state", three), ("four-state", four), ("hypoexp", hypo),
                    ("three-state, no loop", no_loop), ("four-state, last 1/2", half)]:
        print(f"{name:22s} {show(t)}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    try:
        main()
    except CheckFailed as e:
        print("FAIL:", e, file=sys.stderr)
        sys.exit(1)
