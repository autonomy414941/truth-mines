#!/usr/bin/env python3
"""Exact verifier for the equilibrium (stationary-excess) law of S = sum of independent
exponential phases with rates l_i:
    f_e(x) = P(S > x) / E[S],   L_e(s) = Q(s) / (E[S] P(s)),
    P(s) = prod_i (s + l_i),    Q(s) = (P(s) - P(0)) / s.
(i)  rates (5,6,7,8,9): zeros of L_e with Re s > -5 (strictly right of every pole);
     four-rate controls (5,6,7,8) and (6,7,8,9).
(ii) 5 unit-rate phases, law tilted by exp(-2x): sign of kappa_19; four-phase control.
All reported certificates use rational arithmetic.
Exit status 0 iff every check passes.
"""
import sys
from fractions import Fraction as F
from math import comb, factorial

FAILED = []


def check(label, ok, info=""):
    print(("PASS  " if ok else "FAIL  ") + label + (f"  [{info}]" if info else ""))
    if not ok:
        FAILED.append(label)


# Polynomial coefficient lists use ascending powers.
def trim(p):
    p = [F(a) for a in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p or [F(0)]


def padd(p, q):
    m = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(m)])


def pmul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def pdivmod(p, q):
    p, q = trim(p), trim(q)
    if q == [0]:
        raise ZeroDivisionError("division by the zero polynomial")
    quo, rem = [F(0)] * max(1, len(p) - len(q) + 1), list(p)
    while rem != [0] and len(rem) >= len(q):
        k, c = len(rem) - len(q), rem[-1] / q[-1]
        quo[k] = c
        for i, b in enumerate(q):
            rem[i + k] -= c * b
        rem = trim(rem)
    return trim(quo), rem


def pderiv(p):
    return trim([k * p[k] for k in range(1, len(p))])


def pgcd(a, b):
    a, b = trim(a), trim(b)
    while b != [0]:
        a, b = b, pdivmod(a, b)[1]
    return [x / a[-1] for x in a]


def pshift(p, h):
    """Coefficients of p(z + h)."""
    out = [F(0)]
    for a in reversed(p):
        out = padd(pmul(out, [F(h), F(1)]), [a])
    return out


def routh_rhp(p):
    """Number of roots in Re z > 0 read off a regular Routh array. Returns None if any
    first-column entry vanishes; a regular array certifies that no root has Re z = 0."""
    a = trim(p)[::-1]
    n = len(a) - 1
    rows = [a[0::2], a[1::2]]
    while len(rows) < n + 1:
        up, mid = rows[-2], rows[-1]
        if mid[0] == 0 or len(up) < 2:
            return None
        rows.append([(mid[0] * up[j + 1] - up[0] * (mid[j + 1] if j + 1 < len(mid) else 0)) / mid[0]
                     for j in range(len(up) - 1)])
    col = [r[0] for r in rows]
    if any(x == 0 for x in col):
        return None
    return sum((x > 0) != (y > 0) for x, y in zip(col, col[1:]))


def count_right(q, x0):
    """Number of roots of q with Re s > x0."""
    return routh_rhp(pshift(q, x0))


def count_disk(q, c, r):
    """Number of roots of q with |s - c| < r: s = c + r (w - 1)/(w + 1) maps Re w > 0 onto
    the open disk; g(w) = (w + 1)^deg * q(s(w)) keeps the degree iff q(c + r) != 0."""
    d = len(q) - 1
    g = [F(0)]
    for k, qk in enumerate(q):
        t = [qk]
        for _ in range(k):
            t = pmul(t, [c - r, c + r])
        for _ in range(d - k):
            t = pmul(t, [F(1), F(1)])
        g = padd(g, t)
    return routh_rhp(g) if len(g) - 1 == d else None


def equilibrium(rates):
    """P, Q with L_e = Q / (E[S] P), cross-checked against an independent derivation:
    int_0^oo e^{-sx} P(S > x) dx = sum_i [prod_{j<i} l_j/(s + l_j)] / (s + l_i)."""
    lam = [F(x) for x in rates]
    P = [F(1)]
    for lm in lam:
        P = pmul(P, [lm, F(1)])
    Q, rem = pdivmod(padd(P, [-P[0]]), [F(0), F(1)])
    N = [F(0)]
    for i in range(len(lam)):
        t = [F(1)]
        for j, lm in enumerate(lam):
            if j != i:
                t = pmul(t, [lm] if j < i else [lm, F(1)])
        N = padd(N, t)
    mean = sum(1 / lm for lm in lam)
    return lam, P, Q, rem == [0] and N == Q and Q[0] == mean * P[0]


print("(i) rates (5,6,7,8,9): zeros of L_e strictly right of all poles (Re s > -5)")
lam, P, Q, ok = equilibrium([5, 6, 7, 8, 9])
print("      Q(s), descending coefficients:", ", ".join(str(a) for a in reversed(Q)))
check("L_e = Q/(E[S] P): (1 - L_S(s))/(s E[S]) equals the phase-by-phase transform; L_e(0) = 1", ok)
check("poles are exactly -9,...,-5, all simple (P squarefree, gcd(P, Q) = 1)",
      pgcd(P, pderiv(P)) == [1] and pgcd(P, Q) == [1])
edge = -min(lam)
k = count_right(Q, edge)
check("exactly two zeros with Re s > -5, none on Re s = -5 (regular Routh array)", k == 2, f"count={k}")
check("Q(z - 5) has only positive coefficients: no real zero in [-5, oo), so the two are one conjugate pair",
      all(a > 0 for a in pshift(Q, edge)))
check("gcd(Q, Q') = 1: the pair (indeed every zero of L_e) is simple", pgcd(Q, pderiv(Q)) == [1])
A1, A2, B1, B2 = F(-484, 100), F(-483, 100), F(637, 100), F(639, 100)
c, w, r_in, far = (A1 + A2) / 2, (A2 - A1) / 2, F(6371, 1000), F(-12)
check("Re s in (-4.84, -4.83): two zeros with Re s > -4.84, none with Re s >= -4.83",
      count_right(Q, A1) == 2 and count_right(Q, A2) == 0)
check("the other two zeros have Re s < -12, hence lie outside |s + 4.835| < 6.39",
      count_right(Q, far) == 2 and c - far > B2)
check("no zero in |s + 4.835| < 6.371; exactly two in |s + 4.835| < 6.39",
      count_disk(Q, c, r_in) == 0 and count_disk(Q, c, B2) == 2)
check("hence |Im s| in (6.37, 6.39), since 6.371^2 - 0.005^2 > 6.37^2",
      r_in ** 2 - w ** 2 > B1 ** 2)
for rates, lin, quad in (([5, 6, 7, 8], [13, 1], [82, 13, 1]), ([6, 7, 8, 9], [15, 1], [110, 15, 1])):
    lam4, P4, Q4, ok4 = equilibrium(rates)
    k4 = count_right(Q4, -min(lam4))
    tag = f"control {tuple(rates)}"
    check(f"{tag}: transform identity", ok4)
    check(f"{tag}: no zero with Re s > {-min(rates)}", k4 == 0, f"count={k4}")
    check(f"{tag}: Q = (s + {lin[0]})(s^2 + {quad[1]} s + {quad[0]}), zeros {-lin[0]}, "
          f"{-quad[1]}/2 +- i sqrt({4 * quad[0] - quad[1] ** 2})/2", Q4 == pmul(lin, quad))


def kappa_density(n, theta, order):
    """Tilted density proportional to e^{-theta x} P(S > x) = sum_{k<n} x^k e^{-(1+theta)x}/k!.
    Exact raw moments int x^m x^k e^{-ux}/k! dx = (m+k)!/(k! u^{m+k+1}), then cumulants."""
    u = F(1 + theta)
    mom = [sum(F(factorial(m + k), factorial(k)) / u ** (m + k + 1) for k in range(n))
           for m in range(order + 1)]
    mom = [x / mom[0] for x in mom]
    kap = [F(0)] * (order + 1)
    for j in range(1, order + 1):
        kap[j] = mom[j] - sum(comb(j - 1, i - 1) * kap[i] * mom[j - i] for i in range(1, j))
    return kap


def kappa_zeros(n, theta, order):
    """kappa_N = (N-1)! [n u^-N - sum_{k=1}^{n-1} (u - w^k)^-N], u = 1 + theta, w = e^{2 pi i/n}
    (pole -1 of order n, zeros w^k - 1). Power sums exactly in Q[x]/(x^n - 1):
    (u - x)^{-1} = sum_j u^{n-1-j} x^j / (u^n - 1), and sum over w^n = 1 of a(w) = n * a_0."""
    u = F(1 + theta)

    def cmul(a, b):
        out = [F(0)] * n
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[(i + j) % n] += x * y
        return out

    inv = [u ** (n - 1 - j) / (u ** n - 1) for j in range(n)]
    unit = [F(1)] + [F(0)] * (n - 1)
    ok = cmul([u, F(-1)] + [F(0)] * (n - 2), inv) == unit
    kap, pw = [F(0)] * (order + 1), unit
    for N in range(1, order + 1):
        pw = cmul(pw, inv)
        kap[N] = factorial(N - 1) * (n / u ** N - (n * pw[0] - 1 / (u - 1) ** N))
    return kap, ok


print("(ii) n unit-rate phases, equilibrium tilted by exp(-2x): cumulants kappa_1..kappa_19")
for n in (5, 4):
    kd = kappa_density(n, 2, 19)
    kz, ok = kappa_zeros(n, 2, 19)
    check(f"n={n}: (3 - x) times the claimed inverse is 1 in Q[x]/(x^{n} - 1)", ok)
    check(f"n={n}: moment route and zero/pole route agree exactly for kappa_1..kappa_19", kd == kz)
    info = f"kappa_19 / 18! = {kd[19] / factorial(18)}"
    if n == 5:
        check("n=5: kappa_19 < 0, while kappa_1..kappa_18 > 0 (19 is the first negative order)",
              kd[19] < 0 and all(kd[N] > 0 for N in range(1, 19)), info)
    else:
        check("n=4 control: kappa_1..kappa_19 are all > 0, in particular kappa_19 > 0",
              all(kd[N] > 0 for N in range(1, 20)), info)

print()
if FAILED:
    print(f"{len(FAILED)} CHECK(S) FAILED")
    sys.exit(1)
print("ALL CHECKS PASSED")
