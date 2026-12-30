"""Exact weighted-sum tests for every pairing of the moving sextic lists.

These tests compare two different models over finite fields. The motivic
equalities modulo constants do not on their own imply a formula for
the arithmetic phase. Check the predicted sign from the canceled pairs
and the constant factors in the changes of coordinates. All arithmetic is exact.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations

from FullFieldCheck import (
    ONE, Z, add, scale, mul, conj, value, charlog, sum_only, open_sums, boundary,
)
from MirrorCheck import check, chi

ROWS = ("000015", "000024", "000033", "000114", "000123",
        "000222", "000255", "000345", "001122")


def lists(name):
    b = tuple(map(int, name))
    count = Counter(b)
    R = tuple(i for i in range(6) for _ in range(count[i]-1))
    S = tuple(i for i in range(6) if i not in count)
    # Permute the assignments without counting duplicates on repeated R.
    return b, R, sorted(set(permutations(R))), S


def check_prime(p):
    log = charlog(p)
    params = [t for t in range(1, p) if pow(t, 6, p) != 1]
    chars = {(a, c): [Z] + [value([int(i == (a*log[u]+(c-a)*log[(1-u) % p]) % 6)
                                     for i in range(6)]) if u != 1 else Z
                                    for u in range(1, p)]
             for a in range(6) for c in range(6) if a != c}
    traces = {}
    models = comparisons = 0
    phases = Counter()
    for name in ROWS:
        b, R, matchings, S = lists(name)
        torus, closed = open_sums(p, log, b), boundary(p, log, b)
        T = {t: add(torus[6*t % p], closed) for t in params}
        traces[name] = T
        nonzero = tuple(i for i in b if i)
        base = scale(sum_only(p, log, nonzero), F(p)**(1-sum(a != 0 for a in R)))
        for order in matchings:
            # The Kummer product-fiber sum uses no six-variable sums.
            A = [Z, ONE] + [Z]*(p-2)
            J = base
            for a, c in zip(order, S):
                if a:
                    J = mul(J, sum_only(p, log, (c, -a % 6, (a-c) % 6)))
                B = [Z]*p
                for u in range(1, p):
                    if A[u] == Z:
                        continue
                    for v in range(2, p):
                        w = u*v % p
                        B[w] = add(B[w], mul(A[u], chars[a, c][v]))
                A = B
            # In a cancellation use (-1)^a. A remaining match (a,c)
            # with a nonzero gives (-1)^(a-c) in projective Jacobi
            # coordinates. All a's sum to zero modulo six.
            exponent = sum(c for a, c in zip(order, S) if a)
            unit = ((-1)**(log[p-1]*exponent), 0)
            for t in params:
                right = mul(J, A[pow(t, -6, p)])
                check(mul(unit, right) == T[t], "mismatch", p, t, name, order, T[t], right, unit)
                comparisons += 1
            phases[unit] += 1
            models += 1
    for t in params:
        a, w = traces["000015"][t], traces["000123"][t]
        sq = mul(w, conj(w))
        check(a[1] == sq[1] == 0)
        check(chi(1-t**6, p)*a[0]*p**2 == sq[0]-p**4, "adjoint mismatch", p, t)
        check(traces["000255"][t] == conj(traces["000114"][t]))
        check(traces["000345"][t] == conj(w))
    print("p", p, "parameters", len(params), "matchings", models, "phase counts",
          dict(phases), "adjoint and dualities checked")
    return comparisons


if __name__ == "__main__":
    total = sum(check_prime(p) for p in (13, 19, 31, 37, 43))
    print("Kummer model comparisons", total)
