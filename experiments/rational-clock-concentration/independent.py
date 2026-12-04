#!/usr/bin/env python3
"""Blind, independent exact-rational checks (stdlib only; no float enters any decision).

Run with:  python3 -E -B -O <this file>
Each line is a 'check' (expected TRUE) or a deliberately failing 'control'
(expected FALSE).  Exit status 0 iff every check is TRUE and every control is
FALSE.  Decisions use explicit comparisons only.
"""
import sys
from fractions import Fraction as F
from functools import cmp_to_key
from math import comb, factorial, isqrt

RESULTS = []


def record(name, expected, got, info=""):
    got = bool(got)
    RESULTS.append((name, expected, got))
    status = "ok " if got == expected else "BAD"
    kind = "check  " if expected else "control"
    line = "[%s] %s %s -> %s" % (status, kind, name, "TRUE" if got else "FALSE")
    if info:
        line += "  [" + info + "]"
    print(line)


def dec(q, digits=8):
    """Truncated decimal string of a rational, integer arithmetic only."""
    q = F(q)
    neg = q < 0
    if neg:
        q = -q
    n = q.numerator * 10 ** digits // q.denominator
    ip, fp = divmod(n, 10 ** digits)
    return "%s%d.%0*d" % ("-" if neg else "", ip, digits, fp)


# ------------------------------------------------------------------ polynomials
# A polynomial is a list of Fractions, lowest degree first, no trailing zeros.

def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(n)])


def pscale(a, c):
    return trim([c * x for x in a])


def pmul(a, b):
    if not a or not b:
        return []
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return trim(out)


def peval(a, x):
    v = F(0)
    for c in reversed(a):
        v = v * x + c
    return v


def deriv(a):
    return trim([k * a[k] for k in range(1, len(a))])


def pdivmod(a, b):
    a, b = trim(a), trim(b)
    if not b:
        raise ZeroDivisionError("polynomial division by zero")
    q = [F(0)] * max(len(a) - len(b) + 1, 0)
    while a and len(a) >= len(b):
        shift = len(a) - len(b)
        c = F(a[-1]) / b[-1]
        q[shift] = c
        for i, bi in enumerate(b):
            a[shift + i] -= c * bi
        a = trim(a)
    return trim(q), a


def sign(x):
    return (x > 0) - (x < 0)


def count_real_roots(p):
    """Number of distinct real roots of p (degree >= 1), by Sturm's theorem."""
    seq = [trim(p), deriv(p)]
    while True:
        rem = pdivmod(seq[-2], seq[-1])[1]
        if not rem:
            break
        seq.append(pscale(rem, -1))

    def changes(signs):
        nz = [x for x in signs if x != 0]
        return sum(1 for u, v in zip(nz, nz[1:]) if u != v)

    at_plus = [sign(q[-1]) for q in seq]
    at_minus = [sign(q[-1]) * (-1) ** (len(q) - 1) for q in seq]
    return changes(at_minus) - changes(at_plus)


# ------------------------------------------------------------ rational enclosures

def exp_bounds(x, n=None):
    """lo <= e^x <= hi for rational x >= 0.
    lo = sum_{k<n} x^k/k!;  tail <= x^n/n! * sum_j (x/(n+1))^j = x^n/n! * (n+1)/(n+1-x)."""
    x = F(x)
    if x < 0:
        raise ValueError("x must be >= 0")
    if n is None:
        n = 2 * (x.numerator // x.denominator) + 60
    if x >= n + 1:
        raise ValueError("need x < n + 1")
    s, term = F(0), F(1)
    for k in range(n):
        s += term
        term = term * x / (k + 1)
    return s, s + term * (n + 1) / (n + 1 - x)


def atan_partial(x, n):
    x = F(x)
    s, p, x2 = F(0), x, x * x
    for k in range(n):
        s += (-1) ** k * p / (2 * k + 1)
        p *= x2
    return s


def pi_bounds():
    # Machin: pi = 16 atan(1/5) - 4 atan(1/239). For 0 < x <= 1 the alternating
    # Taylor partial sums with an odd (even) number of terms are upper (lower) bounds.
    a_lo, a_hi = atan_partial(F(1, 5), 30), atan_partial(F(1, 5), 31)
    b_lo, b_hi = atan_partial(F(1, 239), 10), atan_partial(F(1, 239), 11)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def sqrt_bounds(n, digits=40):
    sc = 10 ** digits
    a = isqrt(n * sc * sc)
    return F(a, sc), F(a + 1, sc)


PI_LO, PI_HI = pi_bounds()
S3_LO, S3_HI = sqrt_bounds(3)
E_LO, E_HI = exp_bounds(1)


def section0():
    print("\n== 0. rational enclosures used below ==")
    record("3.141592653 < pi_lo <= pi <= pi_hi < 3.141592654", True,
           F(3141592653, 10 ** 9) < PI_LO and PI_HI < F(3141592654, 10 ** 9))
    record("sqrt3_lo^2 < 3 < sqrt3_hi^2", True, S3_LO ** 2 < 3 < S3_HI ** 2)
    record("2.718281828 < e_lo <= e <= e_hi < 2.718281829", True,
           F(2718281828, 10 ** 9) < E_LO and E_HI < F(2718281829, 10 ** 9))
    record("CONTROL pi_hi < 3.14159", False, PI_HI < F(314159, 10 ** 5))


# ------------------------------------------------ 1. factorial / exponential bound

B = F(17, 20)


def f_rat(m, b):
    """Rational factor 2 m! (b m)^m / (2m)!;  f_b(m) = f_rat(m, b) * exp(b m / 2)."""
    return F(2 * factorial(m)) * (b * m) ** m / factorial(2 * m)


def f_bounds(m, b):
    lo, hi = exp_bounds(b * m / 2)
    r = f_rat(m, b)
    return r * lo, r * hi


def section1():
    print("\n== 1. f(m) = 2 m! (b m)^m / (2m)! * exp(b m/2) < 1 for m >= 4, b = 17/20 ==")
    b = B
    for m in (4, 5):
        lo, hi = f_bounds(m, b)
        record("f(%d) < 1 (exact upper enclosure)" % m, True, hi < 1,
               "f(%d) in [%s, %s]" % (m, dec(lo), dec(hi)))
    # Closed general estimate:
    #   f(m+1)/f(m) = b (m+1) (1+1/m)^m e^{b/2} / (2(2m+1))     (exact algebra)
    #              < b e^{1+b/2} (m+1) / (2(2m+1))              ((1+1/m)^m < e)
    #             <= rho := b e^{1+b/2} * 5/18                   (m >= 4)
    # hence f(m) <= f(4) rho^(m-4) < 1 for every m >= 4.
    ok = all(f_rat(m + 1, b) / f_rat(m, b)
             == b * (m + 1) * (1 + F(1, m)) ** m / (2 * (2 * m + 1))
             for m in range(1, 41))
    record("ratio identity (rational part), m = 1..40", True, ok)
    ok = all((1 + F(1, m)) ** m < E_LO for m in range(1, 101))
    record("(1+1/m)^m < e, m = 1..100 (consistency; theorem: log(1+u) < u)", True, ok)
    ok = all((18 * (m + 1) <= 10 * (2 * m + 1)) == (m >= 4) for m in range(1, 1001))
    record("(m+1)/(2(2m+1)) <= 5/18 iff m >= 4  (18m+18 <= 20m+10)", True, ok)
    rho = b * exp_bounds(1 + b / 2)[1] * F(5, 18)
    record("rho = b e^{1+b/2} * 5/18 < 1", True, rho < 1, "rho <= %s" % dec(rho))
    f4_hi = f_bounds(4, b)[1]
    ok = all(f_bounds(m, b)[1] <= f4_hi * rho ** (m - 4) and f_bounds(m, b)[1] < 1
             for m in range(4, 41))
    record("sweep m = 4..40: f(m) <= f(4) rho^(m-4) < 1 (consistency)", True, ok)
    lo, hi = f_bounds(2, b)
    record("CONTROL f(2) < 1 at b = 17/20", False, hi < 1, "f(2) >= %s" % dec(lo))
    lo, hi = f_bounds(4, F(9, 10))
    record("CONTROL f(4) < 1 at b = 9/10", False, hi < 1, "f(4) >= %s" % dec(lo))
    e_lo, e_hi = exp_bounds(1 + b / 2)
    record("CONTROL crude ratio constant from m = 3: b e^{1+b/2} * 4/14 < 1", False,
           b * e_hi * F(4, 14) < 1, "constant >= %s" % dec(b * e_lo * F(4, 14)))


# ------------------------------------------------------------------- 2. pi^2 bound

def section2():
    print("\n== 2. pi^2 / [b (1 - b/72)^2] < 12, b = 17/20 ==")

    def denom(b):
        return b * (1 - b / 72) ** 2

    D = denom(B)
    record("pi^2 < 12 b (1 - b/72)^2 at b = 17/20", True, PI_HI ** 2 < 12 * D,
           "pi^2/[b(1-b/72)^2] in [%s, %s]" % (dec(PI_LO ** 2 / D), dec(PI_HI ** 2 / D)))
    D2 = denom(F(4, 5))
    record("CONTROL same inequality at b = 4/5", False, PI_HI ** 2 < 12 * D2,
           "value >= %s" % dec(PI_LO ** 2 / D2))
    record("CONTROL bound 59/5 = 11.8 instead of 12 at b = 17/20", False,
           PI_HI ** 2 < F(59, 5) * D)


# ----------------------------------------------------- 3. Charlier under Poisson(r)

def stirling2_table(nmax):
    S = [[0] * (nmax + 1) for _ in range(nmax + 1)]
    S[0][0] = 1
    for n in range(1, nmax + 1):
        for k in range(1, n + 1):
            S[n][k] = k * S[n - 1][k] + S[n - 1][k - 1]
    return S


def poisson_moments(r, nmax):
    """E X^n = sum_k S2(n,k) r^k (Touchard), exact for rational r."""
    S = stirling2_table(nmax)
    return [sum((S[n][k] * r ** k for k in range(n + 1)), F(0)) for n in range(nmax + 1)]


def expect(p, M):
    return sum((c * M[k] for k, c in enumerate(p)), F(0))


def charlier_rec(r, nmax):
    """Monic Charlier: C_{n+1} = (x - n - r) C_n - n r C_{n-1}."""
    C = [[F(1)], [-r, F(1)]]
    for n in range(1, nmax):
        C.append(padd(pmul([-(n + r), F(1)], C[n]), pscale(C[n - 1], -n * r)))
    return C[: nmax + 1]


def falling(k):
    p = [F(1)]
    for j in range(k):
        p = pmul(p, [F(-j), F(1)])
    return p


def charlier_explicit(r, n):
    """C_n(x) = sum_k C(n,k) (-r)^(n-k) (x)_k."""
    out = []
    for k in range(n + 1):
        out = padd(out, pscale(falling(k), comb(n, k) * (-r) ** (n - k)))
    return out


def section3():
    print("\n== 3. Monic Charlier under Poisson(r): E[C_m^2] = m! r^m (positive controls) ==")
    mmax = 7
    for r in (F(1, 3), F(1), F(5, 2), F(7)):
        M = poisson_moments(r, 2 * mmax)
        C = charlier_rec(r, mmax)
        ok_mom = all(M[n + 1] == r * sum((comb(n, k) * M[k] for k in range(n + 1)), F(0))
                     for n in range(2 * mmax))
        ok_form = all(C[n] == charlier_explicit(r, n) and len(C[n]) == n + 1 and C[n][-1] == 1
                      for n in range(mmax + 1))
        ok_norm = all(expect(pmul(C[m], C[m]), M) == factorial(m) * r ** m
                      for m in range(mmax + 1))
        ok_orth = all(expect(pmul(C[m], C[n]), M) == 0
                      for m in range(mmax + 1) for n in range(m))
        record("r = %s: E[C_m^2] = m! r^m and E[C_m C_n] = 0 (m != n), m,n <= %d"
               % (r, mmax), True, ok_norm and ok_orth)
        record("r = %s: moments obey E X^(n+1) = r E (X+1)^n; recurrence = explicit monic form"
               % r, True, ok_mom and ok_form)
    r = F(5, 2)
    M = poisson_moments(r, 8)
    C = charlier_rec(r, 3)
    record("CONTROL E[C_3^2] = 4! r^3 (wrong factorial), r = 5/2", False,
           expect(pmul(C[3], C[3]), M) == factorial(4) * r ** 3)
    Cw = charlier_rec(F(2), 1)
    record("CONTROL C_1 built for r' = 2, under Poisson(5/2): E[C_1^2] = 5/2", False,
           expect(pmul(Cw[1], Cw[1]), M) == r)


# ---------------------------------- 4. Lagrange transfer of the Poisson tail k > s

def lagrange_basis(p):
    basis = []
    for i in range(p + 1):
        poly = [F(1)]
        for j in range(p + 1):
            if j != i:
                poly = pscale(pmul(poly, [F(-j), F(1)]), F(1, i - j))
        basis.append(poly)
    return basis


def transfer_data(s, p, r, extra=40):
    """Unnormalised Poisson weights w[k] = r^k/k! (the common factor e^{-r}
    cancels in every statement) and Lagrange values lam[k][i] = l_i(k), k > s."""
    L = lagrange_basis(p)
    N = s + extra
    w = [F(1)]
    for k in range(1, N + 2):
        w.append(w[-1] * r / k)
    lam = {k: [peval(L[i], k) for i in range(p + 1)] for k in range(s + 1, N + 2)}
    return L, w, lam, N


def transferred_measure(s, p, w, lam, N):
    """Keep w on 0..s, move each tail atom k in (s, N] to nodes 0..p with weights l_i(k)."""
    nu = [w[k] for k in range(s + 1)]
    moved = [F(0)] * (p + 1)
    for k in range(s + 1, N + 1):
        for i in range(p + 1):
            moved[i] += w[k] * lam[k][i]
    for i in range(p + 1):
        nu[i] += moved[i]
    return nu, moved


def moment(nu, d):
    return sum((c * x ** d for x, c in enumerate(nu)), F(0))


def section4():
    print("\n== 4. Interpolation at 0..p of the tail k > s, r = (s-p+1)/4 ==")
    cases = [(3, 1), (6, 2), (10, 3), (12, 5), (20, 4), (8, 8)]
    fl = dict.fromkeys(("id", "sign", "mom", "mass", "r", "ratio", "tail"), True)
    for s, p in cases:
        r = F(s - p + 1, 4)
        L, w, lam, N = transfer_data(s, p, r)
        for d in range(p + 1):
            acc = []
            for i in range(p + 1):
                acc = padd(acc, pscale(L[i], F(i) ** d))
            fl["id"] = fl["id"] and acc == [F(0)] * d + [F(1)]
        for k in range(s + 1, N + 2):
            for i in range(p + 1):
                cf = (-1) ** (p - i) * comb(k, i) * comb(k - i - 1, p - i)
                fl["sign"] = fl["sign"] and lam[k][i] == cf
        nu, moved = transferred_measure(s, p, w, lam, N)
        orig = w[: N + 1]
        for d in range(p + 1):
            fl["mom"] = fl["mom"] and moment(nu, d) == moment(orig, d)
        fl["mass"] = fl["mass"] and sum(moved, F(0)) == sum(w[s + 1: N + 1], F(0))
        fl["r"] = fl["r"] and r / (s + 1 - p) == F(1, 4)
        for k in range(s + 1, N + 1):
            for i in range(p + 1):
                cur = w[k] * abs(lam[k][i])
                nxt = w[k + 1] * abs(lam[k + 1][i])
                exact = r * (k - i) / ((k - p) * (k + 1 - i))
                fl["ratio"] = fl["ratio"] and nxt == exact * cur and 4 * nxt <= cur
        for i in range(p + 1):
            tail = sum((w[k] * abs(lam[k][i]) for k in range(s + 1, N + 1)), F(0))
            fl["tail"] = fl["tail"] and 3 * tail <= 4 * w[s + 1] * abs(lam[s + 1][i])
    tag = "(s,p) in " + ", ".join("(%d,%d)" % c for c in cases)
    record("sum_i i^d l_i(x) = x^d as polynomials, d <= p", True, fl["id"], tag)
    record("l_i(k) = (-1)^(p-i) C(k,i) C(k-i-1,p-i) at tail k (signed transfer)", True, fl["sign"])
    record("transferred measure has the same moments d <= p (tail cut at s+40)", True, fl["mom"])
    record("signed mass moved onto 0..p equals the Poisson tail mass", True, fl["mass"])
    record("r/(s+1-p) = 1/4 exactly for r = (s-p+1)/4", True, fl["r"])
    record("w(k+1)|l_i(k+1)| = r(k-i)/((k-p)(k+1-i)) w(k)|l_i(k)| <= w(k)|l_i(k)|/4, k > s",
           True, fl["ratio"])
    record("sum_{k>s} w(k)|l_i(k)| <= (4/3) w(s+1)|l_i(s+1)| (geometric tail)", True, fl["tail"])
    s, p = 10, 3
    L, w, lam, N = transfer_data(s, p, F(s - p + 1, 4))
    nu, _ = transferred_measure(s, p, w, lam, N)
    record("CONTROL moment of degree p+1 also matched (s=10, p=3)", False,
           moment(nu, p + 1) == moment(w[: N + 1], p + 1))
    L2, w2, lam2, N2 = transfer_data(s, p, F(s - p + 1, 2))
    ok = all(4 * w2[k + 1] * abs(lam2[k + 1][i]) <= w2[k] * abs(lam2[k][i])
             for k in range(s + 1, N2 + 1) for i in range(p + 1))
    record("CONTROL ratio <= 1/4 with r = (s-p+1)/2 (s=10, p=3)", False, ok)
    s, p = 6, 2
    L3, w3, lam3, N3 = transfer_data(s, p, F(s - p + 1, 4))
    ok = all(lam3[k][i] >= 0 for k in range(s + 1, N3 + 1) for i in range(p + 1))
    record("CONTROL transfer weights l_i(k) all >= 0 (s=6, p=2)", False, ok)


# ------------------------------------------------------ 5. diagonal Pade of exp(z)

def pade_num(s):
    return [F(factorial(2 * s - j) * factorial(s),
              factorial(2 * s) * factorial(j) * factorial(s - j)) for j in range(s + 1)]


def pade_den(s):
    return [c * (-1) ** j for j, c in enumerate(pade_num(s))]


def pade_defect(s):
    """Coefficients 0..2s+1 of e^z Q_s(z) - P_s(z)."""
    P, Q = pade_num(s), pade_den(s)
    out = []
    for n in range(2 * s + 2):
        c = sum((Q[j] * F(1, factorial(n - j)) for j in range(min(n, s) + 1)), F(0))
        if n <= s:
            c -= P[n]
        out.append(c)
    return out


def section5():
    print("\n== 5. Diagonal Pade [s/s] of exp: order 2s; denominator > 0 on R for even s ==")
    ok_order, ok_const = True, True
    for s in range(1, 13):
        d = pade_defect(s)
        ok_order = ok_order and all(c == 0 for c in d[: 2 * s + 1])
        ok_const = ok_const and d[2 * s + 1] == F((-1) ** s * factorial(s) ** 2,
                                                   factorial(2 * s) * factorial(2 * s + 1))
    record("e^z Q_s - P_s = O(z^(2s+1)), s = 1..12 (order 2s)", True, ok_order)
    record("z^(2s+1) coefficient = (-1)^s s!^2/((2s)!(2s+1)!) != 0 (order exactly 2s)",
           True, ok_const)
    even = (2, 4, 6, 8, 10, 12)
    ok = all(count_real_roots(pade_den(s)) == 0 and pade_den(s)[0] == 1 for s in even)
    record("even s = 2..12: Q_s has no real root and Q_s(0) = 1, so Q_s > 0 on R", True, ok)
    odd = (1, 3, 5, 7, 9, 11)
    ok = all(count_real_roots(pade_den(s)) == 1 for s in odd)
    record("odd s = 1..11: Q_s has exactly one real root (why 'even' matters)", True, ok)
    record("CONTROL order 2s+1 (z^(2s+1) coefficient zero), s = 4", False,
           pade_defect(4)[9] == 0)
    record("CONTROL Q_3 has no real root", False, count_real_roots(pade_den(3)) == 0)


# ----------------------------------------------------- 6. overlap multiplicities

def window_sum(t, upper=2):
    """Sum of 1/j over integers j >= 1 with sqrt(3) t < j < upper * t (rational t > 0).
    With x = pi t and upper = 2 this is {j : j pi/2 < x < j pi/sqrt3}."""
    top = (upper * t) // 1
    js = [j for j in range(1, top + 2) if j < upper * t and j * j > 3 * t * t]
    return sum((F(1, j) for j in js), F(0)), js


def bp_cmp(a, b):
    """Exact comparison of breakpoints ('h', n) = n/2 and ('s', n) = n/sqrt3 (units of pi)."""
    (ka, na), (kb, nb) = a, b
    if ka == kb:
        return (na > nb) - (na < nb)
    if ka == "h":  # na/2 vs nb/sqrt3  <=>  3 na^2 vs 4 nb^2
        u, v = 3 * na * na, 4 * nb * nb
    else:          # na/sqrt3 vs nb/2  <=>  4 na^2 vs 3 nb^2
        u, v = 4 * na * na, 3 * nb * nb
    return (u > v) - (u < v)


def section6():
    print("\n== 6. S(x) = sum{1/j : j pi/2 < x < j pi/sqrt3} <= 1; interval length pi/sqrt3 ==")
    # Proof (t = x/pi; j admissible iff sqrt3 t < j < 2t):
    #  * none admissible: S = 0;  exactly one: S = 1/j <= 1;
    #  * two or more: (2 - sqrt3) t > 1, so t > 2 + sqrt3; each admissible j > sqrt3 t and
    #    there are at most (2 - sqrt3) t + 1 of them, hence
    #    S < (2 - sqrt3)/sqrt3 + 1/(sqrt3 t) < (2/sqrt3 - 1) + (2 sqrt3 - 3)/3 = 4/sqrt3 - 2 < 1.
    T = 60
    bps = [("h", j) for j in range(1, 2 * T + 1)]
    bps += [("s", k) for k in range(1, isqrt(3 * T * T) + 1)]
    bps.sort(key=cmp_to_key(bp_cmp))
    best, best_piece, n_multi, ok_multi, ok_min7 = F(0), None, 0, True, True
    for lo, hi in zip(bps, bps[1:]):
        js = [j for j in range(1, 2 * T + 1)
              if bp_cmp(("h", j), lo) <= 0 and bp_cmp(("s", j), hi) >= 0]
        S = sum((F(1, j) for j in js), F(0))
        if S > best:
            best, best_piece = S, (lo, hi)
        if len(js) >= 2:
            n_multi += 1
            ok_multi = ok_multi and (S + 2) ** 2 < F(16, 3)
            ok_min7 = ok_min7 and min(js) >= 7
    record("exhaustive over all constancy pieces with x/pi <= 60: max S = 1", True,
           best == 1, "max S = %s" % best)
    record("max attained only on 1/2 < x/pi < 1/sqrt3 (j = 1): bound is sharp", True,
           best_piece == (("h", 1), ("s", 1)))
    record("pieces with >= 2 overlaps: S < 4/sqrt3 - 2 and min j >= 7", True,
           ok_multi and ok_min7 and n_multi > 0, "%d such pieces" % n_multi)
    record("4/sqrt3 - 2 < 1  (16/3 < 9)", True, F(16, 3) < 9)
    ok = all((4 * j * j > 3 * (j + 1) ** 2) == (j >= 7) for j in range(1, 1001))
    record("windows W_j and W_(j+1) overlap iff j >= 7", True, ok)
    S, js = window_sum(F(11, 20))
    record("direct: S(11 pi/20) = 1", True, S == 1)
    L_lo, L_hi = PI_LO / S3_HI, PI_HI / S3_LO
    record("1 < pi/sqrt3 < 2: an interval of length pi/sqrt3 holds at most 2 integers", True,
           1 < L_lo and L_hi < 2, "pi/sqrt3 in [%s, %s]" % (dec(L_lo), dec(L_hi)))
    W_lo, W_hi = L_lo - PI_HI / 2, L_hi - PI_LO / 2
    record("rescaled window (pi/2, pi/sqrt3) = W_j/j lies in (0, pi/sqrt3], length > 0", True,
           0 < W_lo and W_hi < L_lo, "length in [%s, %s]" % (dec(W_lo), dec(W_hi)))
    S, js = window_sum(F(20))
    record("CONTROL unweighted multiplicity #{j} <= 1 at x = 20 pi", False, len(js) <= 1,
           "j = %s" % js)
    S, js = window_sum(F(11, 20), upper=4)
    record("CONTROL widened windows j pi/4 < x < j pi/sqrt3: S <= 1 at x = 11 pi/20", False,
           S <= 1, "S = %s" % S)


def main():
    for sec in (section0, section1, section2, section3, section4, section5, section6):
        sec()
    checks = [g for _, e, g in RESULTS if e]
    controls = [g for _, e, g in RESULTS if not e]
    bad = [n for n, e, g in RESULTS if e != g]
    print("\nchecks TRUE: %d/%d; controls FALSE as intended: %d/%d"
          % (sum(checks), len(checks), len(controls) - sum(controls), len(controls)))
    print("ALL GOOD" if not bad else "UNEXPECTED: " + "; ".join(bad))
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
