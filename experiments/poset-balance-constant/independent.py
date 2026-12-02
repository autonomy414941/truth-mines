#!/usr/bin/env python3
"""Independent checks for README.md ("An explicit balance increment for finite posets").

Standard library only. Run:  python3 independent.py

Every check uses exact integer/rational arithmetic, with no tolerances. Floating
point appears only in the random draw of sample posets, never in a check.

Part 1 checks every nontrivial scalar inequality in README.md, for all parameter
values the proof allows (each gate is reduced by hand to a statement about the
extreme case, noted in the comment). Irrational constants enter only through
rational bounds:
    271828/100000 < e < 271829/100000, certified by the factorial series
    sum_{k<=n} 1/k! < e < sum_{k<=n} 1/k! + 1/(n! n),
and comparisons of squares for square roots.
Part 2 reruns the gates with perturbed constants. Each perturbation must make a
named gate fail, which shows the gates are not vacuous.
Part 3 runs finite tests on small posets: exhaustive one-directional two-chain
posets and random general posets. These tests check the cited inputs and the
conditioning steps on small cases. They are evidence, not proofs. Each test must
also examine a positive number of cases, so that an empty loop cannot pass.
"""

from fractions import Fraction as Fr
from itertools import combinations_with_replacement, permutations
from math import comb, factorial, isqrt
import random
import sys

E_LO = Fr(271828, 100000)
E_HI = Fr(271829, 100000)
E_SERIES_TERMS = 10


def e_series_bounds(n):
    """Rationals lo < e < hi from the factorial series truncated after 1/n!.
    The tail sum_{k>n} 1/k! is positive and at most (1/(n+1)!) sum_i (n+1)^-i
    = 1/(n! n)."""
    lo = sum(Fr(1, factorial(k)) for k in range(n + 1))
    return lo, lo + Fr(1, factorial(n) * n)


def sqrt_le(x, y):
    """sqrt(x) <= y for rationals x >= 0, y >= 0."""
    return y >= 0 and x <= y * y


def sqrt_lt(x, y):
    """sqrt(x) < y for rationals x >= 0, y >= 0."""
    return y >= 0 and x < y * y


# ---------------------------------------------------------------- Part 1/2: gates

BASE = dict(
    t=Fr(1, 12), delta0=Fr(7, 25), ell_den=2000, G0=10**12, S=10**19,
    a=Fr(1, 10**21), B=10**32, K=10**47, C=10**86, c=Fr(1, 10**4),
    Nmin=10**189, R=380, F=385, case1=256, e_lo=E_LO, e_hi=E_HI,
)


def gates(p):
    t, d0, ell_den, G0 = p["t"], p["delta0"], p["ell_den"], p["G0"]
    S, a, B, K, C, c = p["S"], p["a"], p["B"], p["K"], p["C"], p["c"]
    Nmin, R, F, case1 = p["Nmin"], p["R"], p["F"], p["case1"]
    e_lo, e_hi = p["e_lo"], p["e_hi"]
    g = {}

    # The rational enclosure of e used below, certified by the factorial series.
    s_lo, s_hi = e_series_bounds(E_SERIES_TERMS)
    g["e enclosure: e_lo < sum 1/k! and sum + 1/(n! n) < e_hi"] = e_lo < s_lo and s_hi < e_hi

    # 7/25 < e^-1 - t, using e < 11/4 (and e really is below 11/4).
    g["deficit: e<11/4 and 7/25 < 4/11 - t"] = e_hi < Fr(11, 4) and d0 < Fr(4, 11) - t

    # Heights are t/sqrt3 apart, so an interval of length G holds <= 1 + (sqrt3/t)G <= 1 + 24G.
    g["packing: sqrt3/t <= 24"] = sqrt_le(3 / (t * t), Fr(24))

    # C0 = 3*12!*12^12 dominates e * 12! / t^12 (from e^z >= z^12/12!, z = t sqrt j).
    C0 = 3 * factorial(12) * 12**12
    g["C0 >= e*12!/t^12"] = e_hi * factorial(12) / t**12 <= C0

    # J0 = floor(G/ell_den) >= G/(2*ell_den) for all G >= G0 (floor x >= x/2 for x >= 1).
    g["J0 >= G/(2*ell_den)"] = Fr(G0, ell_den) >= 1
    # sum_{j>=J0} j^-6 <= J0^-6 + J0^-5/5 <= 2 J0^-5 for J0 >= 1 (worst case J0 = 1).
    g["integral test j^-6"] = 1 + Fr(1, 5) <= 2

    # q <= 2 families * (1+24G) * C0 * 2 J0^-5 <= 4 * 25G * C0 * (2 ell_den/G)^5
    #   = 100 C0 (2 ell_den)^5 G^-4, decreasing in G, so check at G = G0.
    q_bound = Fr(100 * C0 * (2 * ell_den) ** 5, G0**4)
    target = t * t / (4 + t * t)
    g["q < t^2/(4+t^2)"] = q_bound < target
    g["t^2/(4+t^2) == 1/577 (t=1/12)"] = (t != Fr(1, 12)) or target == Fr(1, 577)
    # q/(1-q) is increasing and equals t^2/4 at q = target, so sqrt(q/(1-q)) < t/2.
    g["q/(1-q) < t^2/4"] = q_bound / (1 - q_bound) < t * t / 4

    # Prop 6.2: 4 sqrt3 * ell / (G/4)^2 = 64 sqrt3 / ell_den < t, and |B| >= G/4 >= 2.
    g["Prop 6.2 deficit < t"] = sqrt_lt(3 * Fr(64, ell_den) ** 2, t) and Fr(G0, 4) >= 2

    # (2): sd <= 16 sqrt(3e) G / t^3 < 1e18 for all G < G0: (16 G0 / t^3)^2 * 3e <= 1e36.
    g["rank sd bound < 1e18"] = (16 * G0 / t**3) ** 2 * 3 * e_hi <= Fr(10**36)

    # Transfer contradiction: S^2/8 > (1e18)^2.
    g["S^2/8 > 1e36"] = Fr(S * S, 8) > 10**36

    # Atom of mass > a among <= 4S+1 integers carrying mass >= 3/4.
    g["(3/4)/(4S+1) > a"] = Fr(3, 4) / (4 * S + 1) > a
    # (4): S^2/(B-2S)^2 < a/16.
    g["(4) tail < a/16"] = B > 2 * S and Fr(S * S, (B - 2 * S) ** 2) < a / 16

    # Point bound between two cuts.
    b = 8 / a
    g["b = 8/a integer"] = b.denominator == 1
    g["(2b+2)/K <= 1/(4b)"] = (2 * b + 2) / K <= 1 / (4 * b)
    g["b <= K (so j-b >= 0)"] = b <= K
    g["Bernoulli: 1 - b/(4b) >= 3/4"] = 1 - b / (4 * b) >= Fr(3, 4)
    g["point mass 4/(3(b+1)) <= a/4"] = Fr(4, 3) / (b + 1) <= a / 4

    # Rectangle: g_l <= N/4 since 32M*floor(N/4) > 4MN for every integer N >= Nmin.
    # floor(N/4) >= (N-3)/4, so 32 floor(N/4) - 4N >= 4N - 24, which increases in N.
    g["32 floor(N/4) > 4N for all N >= Nmin"] = 8 * (Nmin - 3) > 4 * Nmin
    # Case N >= case1*M/a, atom j > N/2, cut d <= N/4: a(j-d) > aN/4 >= (case1/4)M,
    # which must be >= 32M >= i-l. Homogeneous in M.
    g["case1 j>N/2: a*(case1 M/a)/4 >= 32M"] = a * (Fr(case1) / a) / 4 >= 32
    # Atom j <= N/2: a(N/2-1)-1 >= a(case1 M/(2a) - 1) - 1 > M; the margin
    # (case1/2 - 1)M - a - 1 increases in M, so check at M = 1.
    g["case1 j<=N/2: a(case1/(2a) - 1) - 1 > 1"] = a * (Fr(case1) / (2 * a) - 1) - 1 > 1
    # Bullet 1: N/4 - B >= N/5 (margin N/20 - B increases in N), then
    # (d'-d)/(v-l) >= (N/5)/(32M), and N >= M/16.
    g["bullet1: N/4 - B >= N/5"] = Fr(Nmin, 4) - B >= Fr(Nmin, 5)
    # Bullet 2 (with N-1-d): N-1-(N/2+4S+B+1) >= N/4 (margin increases in N),
    # then (N/4)/M per index, and N >= M/16.
    g["bullet2: N/2 - 4S - B - 2 >= N/4"] = Fr(Nmin, 2) - 4 * S - B - 2 >= Fr(Nmin, 4)
    slope = min(Fr(1, 5) / 32 / 16, Fr(1, 4) / 16)
    g["bullet slopes: min(1/2560, 1/64) == 1/2560"] = slope == Fr(1, 2560)
    # (5) lower: (1-a/16) slope - 4S/C >= c (worst case v-u = C).
    g["(5) lower slope c"] = (1 - a / 16) * slope - Fr(4 * S, C) >= c
    # (5) upper: r >= 3/a gives v-u < (a/2)(j_v-d): need C/2 > aB/2.
    g["(5) upper: C > aB"] = C > a * B
    g["(5) upper: a/2 + a/16 < a"] = a / 2 + a / 16 < a
    # Three marks.
    g["cC - B > K"] = c * C - B > K
    eps = Fr(B) / (c * C)
    lhs = (1 + Fr(1, 8 * K)) * (1 + eps) / ((1 - eps) * (1 - Fr(1, C)))
    g["slope ratio <= 1 + 1/K"] = lhs <= 1 + Fr(1, K)
    g["three marks: a/4 + 2a/16 < a"] = a / 4 + 2 * a / 16 < a
    # Number of marks: c(1+(s-2)/(8K)) < 3/a  =>  s < 2 + 24K/(ac) <= 1e74.
    s_sup = 2 + 24 * K / (a * c)
    g["s < 1e74"] = s_sup <= 10**74
    # Many good indices => M/8 <= 2Cs => N < case1 M/a <= 16 case1 C s / a < Nmin.
    g["16 case1 C s/a < Nmin"] = 16 * case1 * C * s_sup / a < Nmin
    # Transfer: product >= 10^R gives |H0| >= 10^(R/2); half of it >= Nmin.
    g["|H0|/2 >= Nmin"] = R % 2 == 0 and Fr(10 ** (R // 2), 2) >= Nmin
    # Finish: (D+1)^{-3(D+1)}/12 > 10^{-(3(R+1)(D+1)+2)} >= 10^{-10^F}.
    D = 10**R
    g["D+1 < 10^(R+1)"] = D + 1 < 10 ** (R + 1)
    g["log10 12 < 2"] = 12 < 100
    g["3(R+1)(D+1)+2 < 10^F"] = 3 * (R + 1) * (D + 1) + 2 < 10**F
    # Easy case: BFT < 277/1000 (sqrt5 > 2.23) and 277/1000 + 1/1000 <= 7/25.
    g["BFT < 277/1000"] = Fr(223, 100) ** 2 < 5
    g["277/1000 + 1/1000 <= delta0"] = Fr(278, 1000) <= d0
    return g


def run_gates():
    ok = True
    res = gates(BASE)
    for k, v in res.items():
        print(f"  [{'PASS' if v else 'FAIL'}] {k}")
        ok &= v
    return ok


NEGATIVE = [
    ("t = 1/11", dict(t=Fr(1, 11)), "deficit: e<11/4 and 7/25 < 4/11 - t"),
    ("ell = G^2/200", dict(ell_den=200), "Prop 6.2 deficit < t"),
    ("gap threshold 1e4", dict(G0=10**4), "q < t^2/(4+t^2)"),
    ("gap threshold 1e19", dict(G0=10**19), "rank sd bound < 1e18"),
    ("S = 1e17", dict(S=10**17), "S^2/8 > 1e36"),
    ("a = 1e-19", dict(a=Fr(1, 10**19)), "(3/4)/(4S+1) > a"),
    ("B = 1e20", dict(B=10**20), "(4) tail < a/16"),
    ("K = 1e40", dict(K=10**40), "(2b+2)/K <= 1/(4b)"),
    ("C = 1e50", dict(C=10**50), "cC - B > K"),
    ("c = 1e-3", dict(c=Fr(1, 10**3)), "(5) lower slope c"),
    ("N threshold 1e183", dict(Nmin=10**183), "16 case1 C s/a < Nmin"),
    ("N threshold 3", dict(Nmin=3), "32 floor(N/4) > 4N for all N >= Nmin"),
    ("case1 threshold 100M/a", dict(case1=100), "case1 j>N/2: a*(case1 M/a)/4 >= 32M"),
    ("case1 threshold 4M/a", dict(case1=4), "case1 j<=N/2: a(case1/(2a) - 1) - 1 > 1"),
    ("e upper bound 2718281/10^6", dict(e_hi=Fr(2718281, 10**6)),
     "e enclosure: e_lo < sum 1/k! and sum + 1/(n! n) < e_hi"),
    ("e lower bound 2718282/10^6", dict(e_lo=Fr(2718282, 10**6)),
     "e enclosure: e_lo < sum 1/k! and sum + 1/(n! n) < e_hi"),
    ("rank cutoff 1e370", dict(R=370), "|H0|/2 >= Nmin"),
    ("final exponent 383", dict(F=383), "3(R+1)(D+1)+2 < 10^F"),
    ("delta0 = 0.277", dict(delta0=Fr(277, 1000)), "277/1000 + 1/1000 <= delta0"),
]


def run_negative_gates():
    ok = True
    for label, change, expect in NEGATIVE:
        p = dict(BASE)
        p.update(change)
        res = gates(p)
        hit = not res[expect]
        print(f"  [{'PASS' if hit else 'FAIL'}] {label}: gate '{expect}' fails")
        ok &= hit
    return ok


# ---------------------------------------------- Part 3: two-chain posets (finite tests)
# A two-chain poset on X = x_1<...<x_m, Y = y_1<...<y_n is (m, n, lo, hi) with lo, hi
# nondecreasing. Its linear extensions are the nondecreasing sequences g with
# lo_i <= g_i <= hi_i, where g_i = #{j : y_j before x_i}. x_i < y_j iff hi_i < j;
# y_j < x_i iff lo_i >= j. One-directional (only X -> Y relations) iff lo == 0.

def extensions(m, n, lo, hi):
    out = []

    def rec(i, prev, acc):
        if i == m:
            out.append(tuple(acc))
            return
        for v in range(max(prev, lo[i]), hi[i] + 1):
            acc.append(v)
            rec(i + 1, v, acc)
            acc.pop()

    rec(0, 0, [])
    return out


def unidirectional(m, n):
    """All one-directional two-chain posets: nondecreasing hi in [0, n]."""
    for hi in combinations_with_replacement(range(n + 1), m):
        yield (0,) * m, hi


def dist(exts, i):
    d = {}
    for g in exts:
        d[g[i]] = d.get(g[i], 0) + 1
    tot = len(exts)
    return {k: Fr(v, tot) for k, v in d.items()}


def tail(dd, j):
    return sum((p for k, p in dd.items() if k >= j), Fr(0))


def test_gyy(maxmn=4):
    """Adding X->Y relations makes each g_i stochastically smaller (GYY)."""
    cnt = 0
    for m in range(1, maxmn + 1):
        for n in range(1, maxmn + 1):
            posets = list(unidirectional(m, n))
            ex = {hi: extensions(m, n, lo, hi) for lo, hi in posets}
            for _, hi in posets:
                for _, hi2 in posets:
                    if all(h2 <= h for h2, h in zip(hi2, hi)):  # hi2 has more relations
                        for i in range(m):
                            d1, d2 = dist(ex[hi], i), dist(ex[hi2], i)
                            for j in range(n + 1):
                                if tail(d2, j) > tail(d1, j):
                                    return False, cnt
                        cnt += 1
    return True, cnt


def test_one_point_a(maxmn=5):
    """Pr[g_i = j] <= i/(i+j) in every one-directional poset (gives bound (a))."""
    cnt = 0
    for m in range(1, maxmn + 1):
        for n in range(1, maxmn + 1):
            for lo, hi in unidirectional(m, n):
                ex = extensions(m, n, lo, hi)
                for i in range(1, m + 1):
                    for j, p in dist(ex, i - 1).items():
                        if j >= 1 and p > Fr(i, i + j):
                            return False, cnt
                        cnt += 1
    return True, cnt


def neg_one_point_a():
    """Control: with a Y->X relation (y_2 < x_1) the bound fails."""
    m, n = 1, 3
    ex = extensions(m, n, (2,), (2,))  # y_2 < x_1 < y_3
    return dist(ex, 0)[2] > Fr(1, 3)


def test_one_point_b(maxmn=8):
    """Free chains: max Pr[g_i=j] <= (m+1)/n, i.e. m < a n - 1 => Pr < a."""
    for m in range(1, maxmn + 1):
        for n in range(1, maxmn + 1):
            tot = comb(m + n, m)
            for i in range(1, m + 1):
                for j in range(n + 1):
                    p = Fr(comb(i - 1 + j, j) * comb(m - i + n - j, n - j), tot)
                    if p > Fr(m + 1, n):
                        return False
    return True


def test_free_ratio_and_cut_bound(maxmn=5):
    """Free chains given g_i <= j: p_{l-1}/p_l equals the displayed formula, and
    Pr_P[g_i=j] <= Pr_free[g_i=j | g_i<=j] for every one-directional P."""
    cnt = 0
    for m in range(1, maxmn + 1):
        for n in range(1, maxmn + 1):
            for i in range(1, m + 1):
                for j in range(0, n):
                    hi = tuple(min(n, j) if k + 1 == i else n for k in range(m))
                    hi = tuple(min(h, j) if k + 1 <= i else h for k, h in enumerate(hi))
                    df = dist(extensions(m, n, (0,) * m, hi), i - 1)
                    for l in range(1, j + 1):
                        lhs = df.get(l - 1, 0) / df[l]
                        rhs = (1 + Fr(m - i, n - l + 1)) / (1 + Fr(i - 1, l))
                        if lhs != rhs:
                            return False, cnt
                    pf = df.get(j, Fr(0))
                    for lo, hP in unidirectional(m, n):
                        ex = extensions(m, n, lo, hP)
                        if dist(ex, i - 1).get(j, 0) > pf:
                            return False, cnt
                        cnt += 1
    return True, cnt


def test_ratio_inequality(rng, trials=20000):
    """Exact: under (n-j)/(m-i) <= (1+1/K) j/i and 0 <= d < j, the free ratio at
    l = j-d is >= (1-d/j)/((1+1/K)(1+(d+1)/(n-j))). Also a control without the
    slope hypothesis must fail somewhere."""
    used = viol_free = 0
    for _ in range(trials):
        m = rng.randint(2, 60)
        n = rng.randint(2, 60)
        i = rng.randint(1, m - 1)
        j = rng.randint(1, n - 1)
        d = rng.randint(0, j - 1)
        K = Fr(rng.randint(1, 50), rng.randint(1, 10))
        l = j - d
        ratio = (1 + Fr(m - i, n - l + 1)) / (1 + Fr(i - 1, l))
        lower = (1 - Fr(d, j)) / ((1 + 1 / K) * (1 + Fr(d + 1, n - j)))
        if Fr(n - j, m - i) <= (1 + 1 / K) * Fr(j, i):
            used += 1
            if ratio < lower:
                return False, used, viol_free
        elif ratio < lower:
            viol_free += 1
    return True, used, viol_free


def test_free_mean(maxmn=7):
    """Free shuffle: C(m+n, m) extensions and E g(x_k) = k n/(m+1)."""
    for m in range(1, maxmn + 1):
        for n in range(0, maxmn + 1):
            ex = extensions(m, n, (0,) * m, (n,) * m)
            if len(ex) != comb(m + n, m):
                return False
            for k in range(1, m + 1):
                if Fr(sum(g[k - 1] for g in ex), len(ex)) != Fr(k * n, m + 1):
                    return False
    return True


def cond_mean(ex, cond, f):
    sel = [g for g in ex if cond(g)]
    return (Fr(sum(f(g) for g in sel), len(sel)) if sel else None), len(sel)


def test_two_cut_mean(maxmn=5):
    """Bullet 1: E[g_u | g_l=d, g_v=d'] <= d + (u-l)(d'-d)/(v-l), any one-directional
    P (l = 0 means the deterministic cut before both chains)."""
    cnt = 0
    for m in range(2, maxmn + 1):
        for n in range(1, maxmn + 1):
            for lo, hi in unidirectional(m, n):
                ex = extensions(m, n, lo, hi)
                for l in range(0, m - 1):
                    for u in range(l + 1, m):
                        for v in range(u + 1, m + 1):
                            for d in range(n + 1):
                                for d2 in range(d, n + 1):
                                    mu, k = cond_mean(
                                        ex,
                                        lambda g: (l == 0 or g[l - 1] == d) and g[v - 1] == d2
                                        and (l > 0 or d == 0),
                                        lambda g: g[u - 1])
                                    if k == 0:
                                        continue
                                    cnt += 1
                                    if mu > d + Fr((u - l) * (d2 - d), v - l):
                                        return False, cnt
    return True, cnt


def test_suffix_mean(maxmn=5):
    """Bullet 2: if x_{u+1..m} and y_{1..N-1} are cross-incomparable, then
    E[g_v - g_u | g_u = d] >= (v-u)(N-1-d)/(m-u+1). Control: the variant with
    N-d in place of N-1-d fails on some instance."""
    cnt = 0
    variant_fail = False
    for m in range(2, maxmn + 1):
        for n in range(1, maxmn + 1):
            for lo, hi in unidirectional(m, n):
                ex = extensions(m, n, lo, hi)
                for u in range(1, m):
                    for N in range(1, n + 1):
                        # x_k (k > u) incomparable with y_q (q < N)  <=>  hi_k >= N-1
                        if any(hi[k - 1] < N - 1 for k in range(u + 1, m + 1)):
                            continue
                        for v in range(u + 1, m + 1):
                            for d in range(0, N):
                                mu, k = cond_mean(ex, lambda g: g[u - 1] == d,
                                                  lambda g: g[v - 1] - g[u - 1])
                                if k == 0:
                                    continue
                                cnt += 1
                                if mu < Fr((v - u) * (N - 1 - d), m - u + 1):
                                    return False, cnt, variant_fail
                                if mu < Fr((v - u) * (N - d), m - u + 1):
                                    variant_fail = True
    return True, cnt, variant_fail


def test_cut_factorization(maxmn=5):
    """#{g_i = j} = #ext(prefix {x_<i, y_<=j}) * #ext(suffix), i.e. given the cut the
    two segments are independent and uniform on their induced posets."""
    for m in range(1, maxmn + 1):
        for n in range(1, maxmn + 1):
            for lo, hi in unidirectional(m, n):
                ex = extensions(m, n, lo, hi)
                for i in range(1, m + 1):
                    for j in range(n + 1):
                        if not (lo[i - 1] <= j <= hi[i - 1]):
                            continue
                        lhs = sum(1 for g in ex if g[i - 1] == j)
                        pre = extensions(i - 1, j, lo[:i - 1],
                                         tuple(min(h, j) for h in hi[:i - 1]))
                        suf = extensions(m - i, n - j, (0,) * (m - i),
                                         tuple(h - j for h in hi[i:]))
                        if lhs != len(pre) * len(suf):
                            return False
    return True


# ------------------------------------------------------- general posets (finite tests)

def closure(n, rel):
    r = [row[:] for row in rel]
    for k in range(n):
        for i in range(n):
            if r[i][k]:
                for j in range(n):
                    if r[k][j]:
                        r[i][j] = True
    return r


def random_poset(rng, n, edge_percent):
    perm = list(range(n))
    rng.shuffle(perm)
    rel = [[False] * n for _ in range(n)]
    for a in range(n):
        for b in range(a + 1, n):
            if rng.randrange(100) < edge_percent:
                rel[perm[a]][perm[b]] = True
    return closure(n, rel)


def lin_exts(n, rel):
    out = []
    for perm in permutations(range(n)):
        pos = [0] * n
        for k, x in enumerate(perm):
            pos[x] = k + 1
        if all(pos[i] < pos[j] for i in range(n) for j in range(n) if rel[i][j]):
            out.append(pos)
    return out


def comparable(rel, i, j):
    return rel[i][j] or rel[j][i]


def max_pairs(n, rel):
    best, pairs = 0, []
    for mask in range(1, 1 << n):
        A = [x for x in range(n) if mask >> x & 1]
        H = [y for y in range(n) if not (mask >> y & 1)
             and all(not comparable(rel, a, y) for a in A)]
        if H:
            pr = len(A) * len(H)
            if pr > best:
                best, pairs = pr, [(A, H)]
            elif pr == best:
                pairs.append((A, H))
    return best, pairs


def parts(n, rel, A, H):
    AH = set(A) | set(H)
    L = [z for z in range(n) if z not in AH and any(rel[z][w] for w in AH)]
    U = [z for z in range(n) if z not in AH and z not in L]
    return L, U


def lu_property(n, rel, A, H, L, U):
    lab = {}
    for name, S in (("A", A), ("H", H), ("L", L), ("U", U)):
        for z in S:
            lab[z] = name
    for i in range(n):
        for j in range(n):
            if rel[i][j] and lab[i] != lab[j] and lab[i] != "L" and lab[j] != "U":
                return False
    return True


def add_chain(rel, pos, S):
    S = sorted(S, key=lambda z: pos[z])
    for a, b in zip(S, S[1:]):
        rel[a][b] = True


def transfer_check(n, rel, exts, A0, H0, L, U):
    """Return (ok, worst fiber probability of R). Checks on every linear extension:
    no A0-H0 relation after fixing part orders; only X->Y relations after fixing X, Y;
    middle elements and halves incomparable when h* precedes a*; per first-stage
    fiber, the better orientation has Pr[R] >= 1/2."""
    fibers = {}
    for pos in exts:
        key = tuple(tuple(sorted(S, key=lambda z: pos[z])) for S in (L, A0, H0, U))
        fibers.setdefault(key, []).append(pos)
    worst = Fr(1)
    for key, fib in fibers.items():
        rel1 = [row[:] for row in rel]
        for S in (L, A0, H0, U):
            add_chain(rel1, fib[0], S)
        rel1 = closure(n, rel1)
        if any(comparable(rel1, a, h) for a in A0 for h in H0):
            return False, worst
        As, Hs = list(key[1]), list(key[2])
        a_star = As[(len(As) + 1) // 2 - 1]
        h_star = Hs[(len(Hs) + 1) // 2 - 1]
        best = Fr(0)
        for orient in (0, 1):
            # orient 0: X = L+A0, Y = H0+U, R needs h* before a*.
            # orient 1 (dual): X = U+A0, Y = H0+L in the reversed order.
            Xs = (L if orient == 0 else U) + A0
            Ys = H0 + (U if orient == 0 else L)
            if orient == 0:
                A = [z for z in As if As.index(z) >= As.index(a_star)]
                H = [z for z in Hs if Hs.index(z) <= Hs.index(h_star)]
            else:
                A = [z for z in As if As.index(z) <= As.index(a_star)]
                H = [z for z in Hs if Hs.index(z) >= Hs.index(h_star)]
            good = 0
            for pos in fib:
                rel2 = [row[:] for row in rel1]
                add_chain(rel2, pos, Xs)
                add_chain(rel2, pos, Ys)
                rel2 = closure(n, rel2)
                for x in Xs:
                    for y in Ys:
                        wrong = rel2[y][x] if orient == 0 else rel2[x][y]
                        if wrong:
                            return False, worst
                before = pos[h_star] < pos[a_star] if orient == 0 else pos[h_star] > pos[a_star]
                incomparable = not comparable(rel2, a_star, h_star)
                if before and not incomparable:
                    return False, worst
                if incomparable:
                    if any(comparable(rel2, x, y) for x in A for y in H):
                        return False, worst
                    good += 1
            best = max(best, Fr(good, len(fib)))
        worst = min(worst, best)
        if best < Fr(1, 2):
            return False, worst
    return True, worst


def test_transfer(rng, trials=150):
    cnt = 0
    nonmax_violation = False
    for _ in range(trials):
        n = rng.randint(4, 7)
        rel = random_poset(rng, n, rng.choice([20, 35, 50]))
        best, pairs = max_pairs(n, rel)
        if best == 0:
            continue
        exts = lin_exts(n, rel)
        for A0, H0 in pairs:
            if len(A0) > len(H0):
                A0, H0 = H0, A0
            L, U = parts(n, rel, A0, H0)
            if not lu_property(n, rel, A0, H0, L, U):
                return False, cnt, nonmax_violation
            ok, _ = transfer_check(n, rel, exts, A0, H0, L, U)
            if not ok:
                return False, cnt, nonmax_violation
            cnt += 1
        # Control: some non-maximal incomparable pair breaks the L/U property.
        for mask in range(1, 1 << n):
            A = [x for x in range(n) if mask >> x & 1]
            Hfull = [y for y in range(n) if not (mask >> y & 1)
                     and all(not comparable(rel, a, y) for a in A)]
            for H in ([Hfull[:1]] if Hfull else []):
                L, U = parts(n, rel, A, H)
                if not lu_property(n, rel, A, H, L, U):
                    nonmax_violation = True
    return True, cnt, nonmax_violation


def _round_down(x, prec):
    s = 1 << prec
    return Fr((x.numerator * s) // x.denominator, s)


def _round_up(x, prec):
    s = 1 << prec
    return Fr(-((-x.numerator * s) // x.denominator), s)


def sqrt_bounds(x, prec):
    """Rationals lo <= sqrt(x) <= hi for rational x >= 0, with hi - lo = 2^-prec.
    Uses isqrt(floor(X)) = floor(sqrt(X)) for real X >= 0."""
    s = 1 << prec
    r = isqrt((x.numerator * s * s) // x.denominator)
    return Fr(r, s), Fr(r + 1, s)


def exp_bounds(y, prec):
    """Rationals lo <= exp(y) <= hi for rational y.
    For w = |y|, halve w until z = w/2^r <= 1/2. Then
        T_n(z) <= exp(z) <= T_n(z) + 2 z^(n+1)/(n+1)!,
    where T_n is the Taylor polynomial (all terms are nonnegative) and the
    remainder factor exp(xi) <= exp(1/2) < 2. Square r times with outward
    rounding, then invert if y < 0."""
    w = abs(y)
    r = 0
    while w > Fr(1, 2) * (1 << r):
        r += 1
    z = w / (1 << r)
    n = prec
    term, total = Fr(1), Fr(1)
    for k in range(1, n + 1):
        term = term * z / k
        total += term
    term = term * z / (n + 1)
    wp = prec + r + 8
    lo, hi = _round_down(total, wp), _round_up(total + 2 * term, wp)
    for _ in range(r):
        lo, hi = _round_down(lo * lo, wp), _round_up(hi * hi, wp)
    return (lo, hi) if y >= 0 else (1 / hi, 1 / lo)


def tail_bound_holds(rev, D, var, max_prec=1024):
    """Decide exactly whether rev <= exp(1 - D/sqrt(var)) for rationals rev >= 0,
    D >= 0, var > 0. Refines rational enclosures until they decide. A case that
    stays undecided at max_prec returns False, so this never reports a false pass."""
    if D * D == var:  # exponent is exactly 0
        return rev <= 1
    prec = 32
    while prec <= max_prec:
        s_lo, s_hi = sqrt_bounds(var, prec)
        if s_lo > 0 and exp_bounds(1 - D / s_lo, prec)[0] >= rev:
            return True
        if exp_bounds(1 - D / s_hi, prec)[1] < rev:
            return False
        prec *= 2
    return False


def test_exp_enclosure():
    """Controls for the exact exponential: the enclosure of exp(1) agrees with the
    certified e bounds and is tight, and the tail decision goes both ways near
    exp(-2) = 0.13533..."""
    lo, hi = exp_bounds(Fr(1), 64)
    lo2, hi2 = exp_bounds(Fr(-2), 64)
    return (E_LO < lo <= hi < E_HI and hi - lo < Fr(1, 10**15)
            and Fr(13533, 100000) < lo2 <= hi2 < Fr(13534, 100000)
            and tail_bound_holds(Fr(13533, 100000), Fr(3), Fr(1))
            and not tail_bound_holds(Fr(13534, 100000), Fr(3), Fr(1))
            and tail_bound_holds(Fr(1), Fr(2), Fr(4))
            and not tail_bound_holds(Fr(1, 2), Fr(6), Fr(4)))


def op_stats(n, exts, x, y):
    """Exact Var(Z_y - Z_x) for F uniform in the order polytope, Z = (n+1)F.
    Given the extension, F is the order statistics of n uniforms, and
    (n+1)(U_(j)-U_(i)) has variance k(n+1-k)/(n+2), k = j-i."""
    N = len(exts)
    diffs = [p[y] - p[x] for p in exts]
    mean = Fr(sum(diffs), N)
    within = Fr(sum(abs(k) * (n + 1 - abs(k)) for k in diffs), N * (n + 2))
    between = Fr(sum(k * k for k in diffs), N) - mean * mean
    return mean, within + between


def test_order_polytope_lemmas(rng, trials=120):
    """Finite tests of the cited ACPP inputs: s^2 >= 1/3, correlation inequality,
    balance >= e^-1 - Delta/s, reversal <= exp(1 - Delta/s); HK ideal gap; and the
    signed-reversal identity f(v_i) - i for the height order."""
    cnt = 0
    for _ in range(trials):
        n = rng.randint(3, 6)
        rel = random_poset(rng, n, rng.choice([20, 40, 60]))
        exts = lin_exts(n, rel)
        N = len(exts)
        h = [Fr(sum(p[z] for p in exts), N) for z in range(n)]
        s2 = {}
        for x in range(n):
            for y in range(n):
                if x != y:
                    mean, var = op_stats(n, exts, x, y)
                    if mean != h[y] - h[x]:
                        return False, "order polytope mean"
                    s2[x, y] = var
                    if var < Fr(1, 3):
                        return False, "s^2 >= 1/3"
                    pr = Fr(sum(1 for p in exts if p[x] < p[y]), N)
                    bal = min(pr, 1 - pr)
                    D = abs(h[y] - h[x])
                    # bal >= 1/e - D/s, tested with the certified 1/e < 1/E_LO
                    gap = 1 / E_LO - bal
                    if gap > 0 and D * D < gap * gap * var:
                        return False, "balance"
                    # reversal <= exp(1 - D/s), decided with exact rational enclosures
                    if h[x] < h[y] and not tail_bound_holds(1 - pr, D, var):
                        return False, "tail"
        for x in range(n):
            for y in range(n):
                for z in range(n):
                    if len({x, y, z}) == 3 and s2[x, z] > s2[x, y] + s2[y, z]:
                        return False, "correlation"
        for mask in range(1, (1 << n) - 1):
            I = [z for z in range(n) if mask >> z & 1]
            J = [z for z in range(n) if not (mask >> z & 1)]
            if any(rel[j][i] for i in I for j in J):
                continue
            mx = [i for i in I if not any(rel[i][k] for k in I)]
            mn = [j for j in J if not any(rel[k][j] for k in J)]
            if min(h[j] for j in J) - max(h[i] for i in I) > len(mx) + len(mn) - 1:
                return False, "HK ideal gap"
        order = sorted(range(n), key=lambda z: h[z])
        for p in exts:
            for idx, v in enumerate(order, start=1):
                s = sum(1 for w in order[idx:] if p[w] < p[v]) - \
                    sum(1 for w in order[:idx - 1] if p[w] > p[v])
                if p[v] - idx != s:
                    return False, "signed reversal identity"
        cnt += 1
    return True, cnt


def main():
    rng = random.Random(20261202)
    all_ok = True

    def report(name, ok, extra=""):
        nonlocal all_ok
        all_ok &= bool(ok)
        print(f"  [{'PASS' if ok else 'FAIL'}] {name}{(' - ' + extra) if extra else ''}")

    print("Part 1: exact scalar gates (proof steps)")
    all_ok &= run_gates()
    print("Part 2: negative controls on gates (each perturbation must fail its gate)")
    all_ok &= run_negative_gates()

    print("Part 3: finite tests on small posets (evidence only, not proofs)")
    report("exact exp enclosure: matches e bounds, decides both sides of exp(-2)",
           test_exp_enclosure())
    # Each counted test must also have examined at least one case.
    ok, c = test_gyy()
    report("GYY: added X->Y relations lower g_i stochastically", ok and c > 0,
           f"{c} poset pairs")
    ok, c = test_one_point_a()
    report("one-point (a): Pr[g_i=j] <= i/(i+j)", ok and c > 0, f"{c} atoms")
    report("control: Y->X relation breaks (a)", neg_one_point_a())
    report("one-point (b): free chains, max atom <= (m+1)/n", test_one_point_b())
    ok, c = test_free_ratio_and_cut_bound()
    report("free ratio formula; Pr_P[g_i=j] <= Pr_free[g_i=j | g_i<=j]", ok and c > 0,
           f"{c} cases")
    ok, used, viol = test_ratio_inequality(rng)
    report("ratio lower bound under slope hypothesis (exact)", ok and used > 0,
           f"{used} cases")
    report("control: lower bound fails without slope hypothesis", viol > 0, f"{viol} failures")
    report("free shuffle: C(m+n,m) extensions, mean k n/(m+1)", test_free_mean())
    report("cut factorization of g_i = j", test_cut_factorization())
    ok, c = test_two_cut_mean()
    report("bullet 1: two-cut conditional mean bound", ok and c > 0, f"{c} fibers")
    ok, c, variant = test_suffix_mean()
    report("bullet 2: E[g_v-g_u | g_u=d] >= (v-u)(N-1-d)/(m-u+1)", ok and c > 0,
           f"{c} fibers")
    report("control: the N-d variant (without the -1) fails somewhere", variant)
    ok, c, nm = test_transfer(rng)
    report("transfer: L/U property, chains, unidirectional, Pr[R|fiber] >= 1/2",
           ok and c > 0, f"{c} maximal pairs")
    report("control: non-maximal pair can break L/U property", nm)
    ok, c = test_order_polytope_lemmas(rng)
    report("ACPP inputs (window, correlation, balance, tail, HK gap) and rank identity",
           ok and c > 0, f"{c} posets" if ok else str(c))

    print("ALL CHECKS PASSED" if all_ok else "SOME CHECK FAILED")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
