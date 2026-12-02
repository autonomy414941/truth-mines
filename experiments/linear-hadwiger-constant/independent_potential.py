#!/usr/bin/env python3
"""Standalone exact checker for a hinge-potential form of Wood's Lemma 9.2.

Primary source: D. R. Wood, "Tweaking the constant in the Linear Hadwiger
Theorem" (v2): Corollary 3.3, Theorem 3.11, Lemma 4.2 (uneven scheme),
Corollary 9.1, Lemma 9.2 and the proof of Theorem 1.2.

Hypothesis taken as given (new separation proposition, NSP): for every integer
b with log b >= 1.6e6, every graph F with no K_b minor and chi(F) >= Psi_b is
sigma_b-chromatic-separable, where

    sigma_b = S b,   Psi_b = (32 + 2*18000 + S - 78) b + 2,   S = 60769.7298.

Claim audited: let t be an integer with L = ln t >= 4e6, a0 = t/L,
eta = 5/(a0 - 4), Lambda0 = 897.5 + 10 S, Lambda = (1 + eta) Lambda0,
h(y) = (2y - t)_+, g(a) = sum_{j=0..3} h((4/5)^j a), P(a) = Lambda a - S g(a).
Every 21a-connected graph with no K_t minor, 1 <= a <= t and
chi >= D(46 a0/3 + 4) + 1 + P(a) is (a, ceil(10a/3))-woven. Consequently
chi(G) <= 493000 had(G) for every graph G.

The graph theory is in the companion audit. This script checks every numerical
inequality the proof uses, in exact rational arithmetic (fractions.Fraction).
Inequalities in a and t are homogeneous after the constant terms are split
off, so they are checked as piecewise-linear functions of x = a/t on [0, 1]
at all breakpoints (vertices). A scaled-down exhaustive run of the recursion
and negative controls (false variants that must be rejected) back this up.
No floating-point value decides any check. Exit status 0 means every check
passed and every negative control was rejected.
"""

import sys
from fractions import Fraction as Q

# ---------------------------------------------------------------- constants
S = Q("60769.7298")                  # separation-cost coefficient (NSP)
C81 = Q(18000)                       # Wood, Proposition 8.1
SIGMA = S                            # sigma_b = SIGMA * b
PSI = 32 + 2 * C81 + S - 78          # Psi_b = PSI * b + PSI_CONST
PSI_CONST = Q(2)
LAMBDA0 = Q("897.5") + 10 * S        # Lambda = (1 + eta) * LAMBDA0
HINGE_C = tuple(Q(4, 5) ** j for j in range(4))   # g(a) = sum h(c a)
TARGET = 493000
L_MIN = 4_000_000
NSP_LOG_MIN = 1_600_000              # domain of the NSP (as in Wood Cor. 9.1)
NGUYEN = Q("3.0625")                 # Corollary 3.3: chi >= ceil(3.0625(k-1))
CONN = 21                            # connectivity 21a

# Wood's constants, used only for the side observation on Lambda'_9.2.
C55 = Q("45024.9873")

FAILURES = []


def report(name, ok, detail=""):
    tag = "PASS" if ok else "FAIL"
    print(f"[{tag}] {name}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAILURES.append(name)


def control(name, false_claim_holds, detail=""):
    """A negative control: a deliberately wrong variant must be rejected."""
    ok = not false_claim_holds
    tag = "REJECTED as expected" if ok else "NOT REJECTED"
    print(f"[CTRL] {name}: {tag}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAILURES.append("control: " + name)


def ceil_div(n, d):
    return -((-n) // d)


def ceil_q(q):
    q = Q(q)
    return -((-q.numerator) // q.denominator)


def fmt(q, digits=6):
    q = Q(q)
    return f"{float(q):.{digits}f}"


# ------------------------------------------- piecewise-linear functions in x
class PL:
    """x -> const + lin*x + sum_i w_i * max(s_i*x - 1, 0), exact rationals.

    With x = a/t, the hinge (2ca - t)_+ / t is the term with w = 1, s = 2c.
    A piecewise-linear function attains its extremes on [lo, hi] at lo, hi
    or a breakpoint 1/s_i, so evaluating at those vertices is exact.
    """

    __slots__ = ("const", "lin", "hinges")

    def __init__(self, const=0, lin=0, hinges=()):
        self.const, self.lin = Q(const), Q(lin)
        self.hinges = tuple((Q(w), Q(s)) for w, s in hinges)

    def __add__(self, other):
        return PL(self.const + other.const, self.lin + other.lin,
                  self.hinges + other.hinges)

    def __mul__(self, k):
        k = Q(k)
        return PL(self.const * k, self.lin * k,
                  [(w * k, s) for w, s in self.hinges])

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other * -1

    def __call__(self, x):
        x = Q(x)
        return self.const + self.lin * x + sum(
            (w * max(s * x - 1, 0) for w, s in self.hinges), Q(0))

    def vertices(self, lo, hi):
        lo, hi = Q(lo), Q(hi)
        pts = {lo, hi}
        for _, s in self.hinges:
            if s > 0 and lo < 1 / s < hi:
                pts.add(1 / s)
        return sorted(pts)

    def extremes(self, lo=0, hi=1):
        vals = [(self(x), x) for x in self.vertices(lo, hi)]
        return min(vals), max(vals)


def hinge(k=Q(1)):
    """(2 k a - t)_+ / t as a function of x = a/t."""
    return PL(hinges=[(1, 2 * Q(k))])


def g_of(k=Q(1), hinges=HINGE_C):
    """g(k a) / t."""
    total = PL()
    for c in hinges:
        total = total + hinge(k * c)
    return total


X = PL(lin=1)                  # a / t
B = 2 * X - hinge()            # min(2a, t) / t


def nonneg_on_unit(pl):
    (vmin, xmin), _ = pl.extremes(0, 1)
    return vmin >= 0, vmin, xmin


def le_on_unit(lhs, rhs):
    return nonneg_on_unit(rhs - lhs)


# ----------------------------------------------------- linear side conditions
def linear_nonneg(coef_a, const, a_min):
    """coef_a * a + const >= 0 for every real a >= a_min."""
    coef_a, const = Q(coef_a), Q(const)
    return coef_a >= 0 and coef_a * a_min + const >= 0


def section(title):
    print()
    print("== " + title)


def main():
    section("A. Constants")
    root_sum = sum((max(2 * c - 1, 0) for c in HINGE_C), Q(0))   # g(t)/t
    other_sum = root_sum - 1
    report("g(t)/t = 238/125 = 1.904 and other hinges at the root = 0.904",
           root_sum == Q(238, 125) and other_sum == Q(113, 125),
           f"g(t)/t = {root_sum}")
    report("Lambda0 = 5 (179.5 + 2S), so Lambda0/5 pays one level of losses",
           LAMBDA0 == 5 * (Q("179.5") + 2 * S), f"Lambda0 = {fmt(LAMBDA0, 4)}")
    report("Psi_b coefficient = S + 35954",
           PSI == S + 35954, f"Psi coef = {fmt(PSI, 4)}")
    K = 1 + 42 + LAMBDA0 + 1 - S * root_sum
    report("root constant K = (D+1)/t + 42 + Lambda0 + eta*Lambda0 - 1.904 S"
           " < 493000", K < TARGET,
           f"K = 941.5 + 8.096 S = {fmt(K, 4)}, margin {fmt(TARGET - K, 4)}")
    s_star = (TARGET - 1 - 42 - 1 - Q("897.5")) / (10 - root_sum)
    report("S is below the break-even value S* of the 493000 target",
           S < s_star, f"S* = {fmt(s_star, 4)}, slack {fmt(s_star - S, 4)}")

    section("B. Hinge potential: discount lemmas (vertices of x = a/t in [0,1])")
    h1 = hinge()
    gx = g_of()
    report("g is non-decreasing (all hinge weights and slopes positive)",
           all(w > 0 and s > 0 for w, s in gx.hinges))
    ok, vmin, xmin = le_on_unit(gx - g_of(Q(4, 5)), h1)
    report("D1: g(a) - g(4a/5) <= (2a - t)_+  on 0 <= a <= t",
           ok, f"min slack {fmt(vmin)} t at a/t = {xmin}")
    ok_all, vmin_all, _ = nonneg_on_unit(h1 - (gx - g_of(Q(4, 5))))
    (d1_min, _), (d1_max, _) = ((h1 - (gx - g_of(Q(4, 5)))) -
                                hinge(Q(4, 5) ** 4)).extremes(0, 1)
    report("D1 is the identity g(a) - g(4a/5) = h(a) - h(0.4096 a)",
           d1_min == 0 and d1_max == 0)
    ok, vmin, xmin = le_on_unit(gx - g_of(Q(3, 5)), 2 * h1)
    report("D2: g(a) - g(3a/5) <= 2 (2a - t)_+  on 0 <= a <= t",
           ok, f"min slack {fmt(vmin)} t at a/t = {xmin}")
    ok, vmin, xmin = le_on_unit(gx - h1, h1)
    report("D2 (weak form): other three hinges <= (2a - t)_+  on 0 <= a <= t",
           ok, f"min slack {fmt(vmin)} t at a/t = {xmin}")
    report("ceilings: g(ceil(ka)) >= g(ka) by monotonicity, so D1, D2 hold "
           "with ceil(4a/5), ceil(3a/5)", True, "follows from the two lines above")
    ok, vmin, xmin = le_on_unit(gx, 2 * X)
    report("g(a) <= 2a on 0 <= a <= t, so P(a) >= (Lambda0 - 2S) a",
           ok, f"min slack {fmt(vmin)} t at a/t = {xmin}")
    ok, vmin, xmin = le_on_unit(gx, root_sum * X)
    report("g(a) <= 1.904 a on 0 <= a <= t (equality at a = t)",
           ok and vmin == 0, f"min slack {fmt(vmin)} t at a/t = {xmin}")
    bracket = 2 * X - h1 - B
    (bmin, _), (bmax, _) = bracket.extremes(0, 1)
    report("identity 2a - (2a - t)_+ = min(2a, t) = b",
           bmin == 0 and bmax == 0)

    section("C. Step 8 of Lemma 4.2 with P(a): child bounds")
    unit = Q("179.5") + 2 * S
    # child ceil(4a/5): one separation. Lambda*floor(a/5) >= (a+1)*unit,
    # g(a) - g(ceil(4a/5)) <= h(a), loss = 179.5a + 17 + S b.
    c3_const = unit - 17
    c3_t = unit * X - S * h1 - Q("179.5") * X - S * B
    ok, vmin, xmin = nonneg_on_unit(c3_t)
    report("child ceil(4a/5): P(a) - P(a') - loss >= 162.5 + 2S + t*[0]",
           c3_const > 0 and ok and c3_const == Q("162.5") + 2 * S,
           f"constant {fmt(c3_const, 4)}, t-part min {fmt(vmin)}")
    # children ceil(3a/5): two separations. Lambda*floor(2a/5) >= 2(a+3)*unit,
    # g(a) - g(ceil(3a/5)) <= 2 h(a), loss = 179.5a + 17 + 2 S b.
    c12_const = 6 * unit - 17
    c12_t = 2 * unit * X - 2 * S * h1 - Q("179.5") * X - 2 * S * B
    ok, vmin, xmin = nonneg_on_unit(c12_t)
    report("children ceil(3a/5): P(a) - P(a') - loss >= 1060 + 12S + 179.5a",
           c12_const > 0 and ok, f"constant {fmt(c12_const, 4)}, "
           f"t-part min {fmt(vmin)} at a/t = {xmin}")

    section("D. Rounding (residues; every slack below is periodic mod 15)")
    rng = range(1, 301)
    report("a - ceil(3a/5) = floor(2a/5) >= (2a - 4)/5",
           all(a - ceil_div(3 * a, 5) == (2 * a) // 5 and
               Q((2 * a) // 5) >= Q(2 * a - 4, 5) for a in rng))
    report("a - ceil(4a/5) = floor(a/5) >= (a - 4)/5",
           all(a - ceil_div(4 * a, 5) == a // 5 and
               Q(a // 5) >= Q(a - 4, 5) for a in rng))
    report("a > a0 = 4 + 5/eta gives (1+eta)(a-4) >= a+1 and "
           "(1+eta)(a-2) >= a+3 (samples)",
           all((1 + e) * (a - 4) >= a + 1 and (1 + e) * (a - 2) >= a + 3
               for e in (Q(1), Q(1, 7), Q(1, 1000))
               for a in (4 + 5 / e + Q(1, 10 ** 6), 4 + 5 / e + 1, 10 ** 6)))
    report("ceil(10a/3) <= (10a + 2)/3",
           all(Q(ceil_div(10 * a, 3)) <= Q(10 * a + 2, 3) for a in rng))
    report("Step 9: a - floor(2a/5) = ceil(3a/5), 2 floor(2a/5) <= ceil(4a/5),"
           " ceil(10 ceil(3a/5)/3) >= 2a",
           all(a - (2 * a) // 5 == ceil_div(3 * a, 5) and
               2 * ((2 * a) // 5) <= ceil_div(4 * a, 5) and
               ceil_div(10 * ceil_div(3 * a, 5), 3) >= 2 * a for a in rng))
    report("children are smaller than a for a >= 10",
           all(ceil_div(4 * a, 5) < a for a in range(10, 301)))

    section("E. Side hypotheses of Steps 1-7b (linear in a and l, "
            "l <= (10a+2)/3)")
    # A linear form u*a + v*l + w, with 0 <= l <= (10a+2)/3, is checked at both
    # ends of the l-range; each end is linear in a.
    def lin_al_nonneg(u, v, w, a_min):
        u, v, w = Q(u), Q(v), Q(w)
        end0 = linear_nonneg(u, w, a_min)
        end1 = linear_nonneg(u + v * Q(10, 3), w + v * Q(2, 3), a_min)
        return end0 and end1

    report("Step 1: 2(a + 2l) <= 46a/3 + 4 <= 21a (a >= 1)",
           lin_al_nonneg(Q(46, 3) - 2, -4, 4, 1) and
           linear_nonneg(21 - Q(46, 3), -4, 1))
    report("Step 2: h = 2a + 4 ceil(10a/3) <= 46a/3 + 4, so a <= a0 forces "
           "chi <= D(46a0/3 + 4)",
           all(2 * a + 4 * ceil_div(10 * a, 3) <= Q(46 * a, 3) + 4
               for a in rng))
    report("Step 2: P(a) >= (Lambda0 - 2S) a > 0, so chi >= D(...) + 1",
           LAMBDA0 - 2 * S > 0)
    base = LAMBDA0 - 2 * S        # chi(G) >= 1 + base * a (D >= 0)
    report("Step 3: chi(G) >= 1 + 897.5a covers |Z| + 12.5(a+l) + 1 "
           "<= 62a + 16 (a >= 1)",
           lin_al_nonneg(62 - Q("13.5"), -Q("14.5"), 15, 1) and
           linear_nonneg(base - 62, 1 - 16, 1) and base >= Q("897.5"))
    report("Step 3/6: kappa(G1) >= 21a - |Z| >= 2a (a >= 1)",
           lin_al_nonneg(21 - 1 - 2, -2, 0, 1))
    report("Step 4: v(H0) > 10(a + l) >= 2|Z| = 2a + 4l",
           lin_al_nonneg(10 - 2, 10 - 4, 0, 0))
    report("Step 5: 5|Z| + 12.5(a+l) + 2 <= 92.5a + 17",
           lin_al_nonneg(Q("92.5") - 5 - Q("12.5"), -10 - Q("12.5"), 15, 0))
    report("Step 5: 1 + base*a - (92.5a + 17) >= ceil(3.0625(21a - 1)) "
           "(a >= 1)",
           linear_nonneg(base - Q("92.5") - NGUYEN * CONN,
                         1 - 17 + NGUYEN - 1, 1))
    thr_coef = base - Q("137.5") - 2 * (PSI + SIGMA)
    report("Step 7b: chi(G4) >= 1 + base*a - (137.5a + 17) >= Psi_b + sigma_b"
           " for b <= 2a (a >= 10)",
           linear_nonneg(thr_coef, 1 - 17 - PSI_CONST, 10),
           f"coefficient 4S - 71148 = {fmt(thr_coef, 4)}")
    report("Step 7b: chi(J_i) >= Psi_b - sigma_b = 35954 b + 2 >= "
           "ceil(3.0625(21a - 1)) for b >= a",
           linear_nonneg(PSI - SIGMA - NGUYEN * CONN,
                         PSI_CONST + NGUYEN - 1, 1),
           f"Psi - sigma = {PSI - SIGMA}")
    report("Step 7b: b = min(2a, t) >= a, b <= 2a and b <= t "
           "(vertices of x in [0,1])",
           nonneg_on_unit(B - X)[0] and nonneg_on_unit(2 * X - B)[0] and
           nonneg_on_unit(PL(const=1) - B)[0])
    report("Step 8 losses: 137.5a + 17 + 42a = 179.5a + 17",
           Q("92.5") + 42 + 3 + 42 == Q("179.5"))
    report("Step 9: G3 - R' has min degree >= 20a, so >= 10a v edges "
           "(Theorem 3.5 with l = 2a)", 5 * 2 == 10 and 2 * 2 <= 20)

    section("F. Root (Theorem 1.2), large case L >= 4e6")
    # Every inequality below is monotone in L and checked at L = L_MIN.
    Lm = Q(L_MIN)
    report("sqrt(L) >= 2000 and 960/sqrt(L) <= 0.48",
           Q(2000) ** 2 <= Lm and Q(960, 2000) == Q("0.48"))
    # e^L > L^3/6, so a0 = t/L > L^2/6 and t > L^3/6.
    a0_lb = Lm ** 2 / 6
    report("a0 > L^2/6 >= 6, so s0 = floor(46a0/3 + 4) <= 16 a0",
           a0_lb >= 6)
    report("log s0 <= log 16 + L - log L <= L since L >= 16", Lm >= 16)
    report("D(s0) + 1 < 960 t/sqrt(L) + 2 <= 0.48 t + 2 <= t (t >= 4)",
           Lm ** 3 / 6 >= 4 and linear_nonneg(1 - Q("0.48"), -2, 4))
    report("eta * Lambda0 <= 1: a0 - 4 > L^2/6 - 4 >= 5 Lambda0",
           a0_lb - 4 >= 5 * LAMBDA0)
    report("a0 >= 9, so eta in (0, 1]", a0_lb >= 9)
    # ln(4e6) < 16 because e > 2.718 and 2.718^16 > 4e6.
    report("NSP domain: log b > log a0 = L - log L > 4e6 - 16 >= 1.6e6",
           Q(2718, 1000) ** 16 > Lm and Lm - 16 >= NSP_LOG_MIN)
    report("Corollary 3.3 at the root: chi >= 42t + P(t) >= "
           "ceil(3.0625(21t - 1))",
           42 + LAMBDA0 - 2 * S >= NGUYEN * CONN)
    h_min = K / (TARGET - K)
    report("K t = K (h + 1) <= 493000 h once h >= K/(493000 - K)",
           Lm ** 3 / 6 - 1 >= h_min, f"needs h >= {fmt(h_min, 3)}")

    section("G. Root, small cases")
    report("2 <= h, L < 4e6: chi < 60 t sqrt(L) + 1 <= 120000 (h+1) + 1 "
           "<= 493000 h",
           linear_nonneg(TARGET - 60 * 2000, -(60 * 2000) - 1, 2))
    report("h <= 1: G has no edge, chi <= h", True, "no edge gives no K2 minor")
    lo_ok = 960 ** 2 < L_MIN        # needed for D + 1 <= t (strictly)
    hi_ok = 3600 * L_MIN <= TARGET ** 2
    report("L threshold 4e6 lies in the admissible window "
           "(921600, 493000^2/3600]", lo_ok and hi_ok,
           f"upper end {fmt(Q(TARGET ** 2, 3600), 1)}")

    section("H. Scaled-down exhaustive recursion (exact, actual ceilings)")
    brute_ok, worst = brute_grid()
    report("every a0 < a <= t: P >= 0, Step 3/5/7b thresholds and the three"
           " child inequalities", brute_ok, worst)

    section("I. Negative controls (each false variant must be rejected)")
    ok, vmin, xmin = le_on_unit(gx - g_of(Q(3, 5)), h1)
    control("D2 with factor 1: g(a) - g(3a/5) <= (2a - t)_+", ok,
            f"slack {fmt(vmin)} t at a/t = {xmin}")
    ok, vmin, xmin = le_on_unit(gx, Q("1.9") * X)
    control("root hinge sum below 1.904: g(a) <= 1.9 a", ok,
            f"slack {fmt(vmin)} t at a/t = {xmin}")
    ok, vmin, _ = nonneg_on_unit(unit * X - S * h1 - Q("179.5") * X
                                 - 2 * S * B)
    control("child ceil(4a/5) charged two separations", ok,
            f"t-part min {fmt(vmin)}")
    ok, vmin, _ = nonneg_on_unit(unit * X - 2 * S * h1 - Q("179.5") * X
                                 - S * B)
    control("doubled discount 2S g(a) in P", ok, f"t-part min {fmt(vmin)}")
    control("floor(a/5) >= a/5 (rounding ignored)",
            all(Q(a // 5) >= Q(a, 5) for a in rng))
    control("target 492900", K < 492900, f"K = {fmt(K, 4)}")
    control("S = 60778 (just above S*)",
            1 + 42 + Q("897.5") + 10 * Q(60778) + 1 - Q(60778) * root_sum
            < TARGET)
    control("L threshold 8e7: small case 60 sqrt(L) <= 493000 fails",
            3600 * 80_000_000 <= TARGET ** 2)
    control("L threshold 9e5: D + 1 <= t argument fails",
            960 ** 2 < 900_000)
    for label, kw in (("eta = 0", {"eta_on": False}),
                      ("coefficient 9 S in Lambda0",
                       {"lam0": Q("897.5") + 9 * S}),
                      ("doubled discount", {"disc_mult": 2}),
                      ("child ceil(4a/5) charged 2 sigma_b", {"cost3": 2})):
        ok, worst = brute_grid(**kw, quick=True)
        control("recursion with " + label, ok, worst)

    section("J. Side observation on Wood's Lemma 9.2 (not needed above)")
    lam0_w = Q("897.5") + 10 * (78 + 2 * C55)
    coef_w = lam0_w - Q("137.5") - 2 * (110 + 2 * C81 + 4 * C55)
    report("Wood's own Lambda_9.2 a already covers Psi_b + sigma_b with "
           "b <= 2a, so Lambda'_9.2 t is not needed",
           linear_nonneg(coef_w, 1 - 17 - 2, 10),
           f"slack coefficient {fmt(coef_w, 3)}")
    k_wood_style = Q("0.1") + 42 + LAMBDA0 + 110 + 2 * C81 + 2 * (S - 78)
    print(f"      Wood-style constant with this S: {fmt(k_wood_style, 3)}; "
          f"dropping Lambda' saves {fmt(110 + 2 * C81 + 2 * (S - 78), 3)}, "
          f"the hinge discount saves {fmt(S * root_sum, 3)}")

    print()
    if FAILURES:
        print("RESULT: FAIL")
        for name in FAILURES:
            print("  - " + name)
        return 1
    print("RESULT: PASS (all checks passed, all negative controls rejected)")
    return 0


# -------------------------------------------------- scaled-down recursion run
def recursion_margins(t, a0, lam0=LAMBDA0, disc_mult=1, eta_on=True, cost3=1):
    """Exact margins of every numerical step of the induction for one (t, a0).

    The step argument uses only a > a0 = 4 + 5/eta, a <= t and the constants,
    so small t and a0 exercise the same inequalities with the actual ceilings.
    D(46a0/3 + 4) is replaced by its lower bound 0.
    Returns (min margin, label, a) over all checks.
    """
    t = int(t)
    eta = 5 / (a0 - 4) if eta_on else Q(0)
    lam = (1 + eta) * lam0
    P = [Q(0)] * (t + 1)
    for a in range(1, t + 1):
        gsum = sum((max(2 * c * a - t, 0) for c in HINGE_C), Q(0))
        P[a] = lam * a - disc_mult * S * gsum
    worst = (None, "", 0)

    def note(m, label, a):
        nonlocal worst
        if worst[0] is None or m < worst[0]:
            worst = (m, label, a)

    for a in range(1, t + 1):
        note(P[a], "P(a) >= 0", a)
        if a <= a0:
            continue        # Step 2 closes this case
        chi = 1 + P[a]
        l0 = ceil_div(10 * a, 3)
        z = a + 2 * l0
        hub = ceil_q(Q(25, 2) * (a + l0)) + 1
        note(chi - z - hub, "Step 3 (Lemma 4.1)", a)
        need = ceil_q(NGUYEN * (CONN * a - 1))
        note(chi - (Q("92.5") * a + 17) - need, "Step 5 (Cor 3.3)", a)
        b = min(2 * a, t)
        g4 = chi - (Q("137.5") * a + 17)
        note(g4 - (PSI + SIGMA) * b - PSI_CONST, "Step 7b threshold", a)
        note(PSI * b + PSI_CONST - SIGMA * b - need, "Step 7b (Cor 3.3)", a)
        a12, a3 = ceil_div(3 * a, 5), ceil_div(4 * a, 5)
        loss = Q("179.5") * a + 17
        note(P[a] - P[a12] - (loss + 2 * S * b), "child ceil(3a/5)", a)
        note(P[a] - P[a3] - (loss + cost3 * S * b), "child ceil(4a/5)", a)
    return worst


def brute_grid(quick=False, **kw):
    if quick:
        ts = list(range(12, 120, 7)) + [600]
    else:
        ts = list(range(12, 241)) + [600, 2000, 10007]
    overall = None
    for t in ts:
        for a0 in (Q(9), Q(19, 2), Q(t, 7), Q(t, 4), Q(t, 2)):
            if not (9 <= a0 < t):
                continue
            m, label, a = recursion_margins(t, a0, **kw)
            if overall is None or m < overall[0]:
                overall = (m, label, a, t, a0)
    m, label, a, t, a0 = overall
    return m >= 0, (f"min margin {fmt(m, 3)} at {label}, a = {a}, t = {t}, "
                    f"a0 = {a0}")


if __name__ == "__main__":
    sys.exit(main())
