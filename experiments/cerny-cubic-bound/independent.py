#!/usr/bin/env python3
"""Independent exact verifier for the candidate (7/48 - 1e-20) n^3 argument.

Only exact integers / Fractions are used. Usage:
    python3 -B independent.py [path/to/bands.csv]
The CSV defaults to corank-bands.csv beside this script; its header is
lower,upper,band_start with integers scaled by 10000.
Exit code 0 iff the baseline passes every check AND every negative control
fails the check it targets.
"""
import csv
import sys
from fractions import Fraction as F
from pathlib import Path

# ---------------------------------------------------------------- constants
T = 10**17
Q = 50 * T
d = F(1, Q)
BETA = F(1, 10**7)
E = 10**5 * Q              # D_epsilon in Case 1
J1 = 10**10 * Q**2         # J = M in Case 1
M_CAP = 10000              # M in the Case 3 compression cap
UNIT = 10000               # rows are scaled by 1e4
WIDTH = 10                 # window width .001 in units
TARGET = F(1, 10**20)
SEVEN48 = F(7, 48)


def base_params(rows):
    return dict(rows=list(rows), T=T, Q=Q, d=d, beta=BETA, E=E, J=J1,
                M=M_CAP, target=TARGET, mu=F(3, 50) * d, escape=F(501, 1000),
                omega_claim=F(11, 100000), D_eta=T,
                bern=dict(BERN))


# ------------------------------------------------- exact polynomial helpers
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pmul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def psc(a, s):
    return [x * s for x in a]


def ppow(a, k):
    out = [F(1)]
    for _ in range(k):
        out = pmul(out, a)
    return out


def peq(a, b):
    diff = padd(a, psc(b, -1))
    return all(x == 0 for x in diff)


def bernstein(coeffs, alpha, c0):
    """sum_k coeffs[k] t^k u^(m-k), t = alpha (c - c0), u = 1 - t, as poly in c."""
    m = len(coeffs) - 1
    t = [-alpha * c0, alpha]
    u = [1 + alpha * c0, -alpha]
    out = [F(0)]
    for k, b in enumerate(coeffs):
        out = padd(out, psc(pmul(ppow(t, k), ppow(u, m - k)), b))
    return out


K55 = F(55, 82944)
# Coefficients exactly as printed in Lemma rational-payment (binomials folded in).
BERN = {
    "i": [F(238, 81), F(385, 81), F(168, 81), F(205, 81), F(0)],
    "ii": [F(16149, 125000), 5 * F(132433, 937500), 10 * F(1309903, 11250000),
           10 * F(148757, 1406250), 5 * F(151949, 1265625), F(371, 151875)],
    "iii": [F(19, 32400), 3 * F(47, 61200), 3 * F(899, 1040400), F(6848, 7860800)],
    "iv": [F(265, 78608) - K55, 3 * (F(565, 166464) - K55), 3 * (F(235, 117504) - K55), F(0)],
    "v": [F(0), 3 * (F(7139, 8294400) - K55), 3 * (F(878431, 829440000) - K55),
          F(104356331, 82944000000) - K55],
}
# u^4 t^0 ... order: coeffs[k] multiplies t^k u^(m-k); BERN["i"] is written u^4, t u^3, ...
C = [F(0), F(1)]            # the variable c
ONE = [F(1)]


def srat_low():             # c <= 6/17: (3c + 3c^2 - 23c^3)/48
    return [F(0), F(3, 48), F(3, 48), F(-23, 48)]


def srat_high():            # c >= 6/17: a = 17c/12, b = (1+c)/2
    a = [F(0), F(17, 12)]
    b = [F(1, 2), F(1, 2)]
    cube = padd(ppow(b, 3), psc(ppow(a, 3), -1))
    return padd(psc(cube, F(1, 6)), psc(pmul(ppow(C, 2), padd(b, psc(a, -1))), -1))


def bernstein_identities(bern):
    res = {}
    base = padd(pmul([1, 0, 8], [3, 3, -23]), psc(pmul([0, 48], [F(1, 2), -1]), -1))
    res["i"] = peq(padd(base, [F(-5, 81)]), bernstein(bern["i"], F(3), F(0)))
    lhs = padd(pmul(C, base), psc([1, 0, 8], F(-48, 5000)))
    res["ii"] = peq(lhs, bernstein(bern["ii"], F(30, 7), F(1, 10)))
    quarter = psc(ppow([F(1, 2), F(-1)], 2), F(1, 4))
    lhs = padd(padd(srat_low(), psc(quarter, -1)), [F(-1, 400)])
    res["iii"] = peq(lhs, bernstein(bern["iii"], F(51), F(1, 3)))
    lhs = padd(padd(srat_high(), psc(quarter, -1)), [-K55])
    res["iv"] = peq(lhs, bernstein(bern["iv"], F(34, 5), F(6, 17)))
    a = [F(0), F(17, 12)]
    b = [F(1, 2), F(1, 2)]
    lhs = padd(psc(padd(ppow(C, 3), [F(-1, 8)]), F(1, 6)),
               padd(psc(padd(ppow(b, 3), psc(ppow(a, 3), -1)), F(1, 6)),
                    psc(pmul(psc(C, F(1, 2)), padd(b, psc(a, -1))), -1)))
    res["v"] = peq(padd(lhs, [-K55]), bernstein(bern["v"], F(200), F(1, 2)))
    res["coeffs_nonneg"] = all(x >= 0 for v in bern.values() for x in v)
    # the closed-form srat_low must agree with srat_high's definition with a = 1/2
    a2 = [F(1, 2)]
    b = [F(1, 2), F(1, 2)]
    alt = padd(psc(padd(ppow(b, 3), [-F(1, 8)]), F(1, 6)), psc(pmul(ppow(C, 2), padd(b, psc(a2, -1))), -1))
    res["srat_low_form"] = peq(alt, srat_low())
    res["6/17_breakpoint"] = F(17, 12) * F(6, 17) == F(1, 2)
    return res


# -------------------------------------------------------- the actual checks
def row_cap_int(L, H, Z, use_candidate_numerator=True):
    """Integer cross-multiplied test of
        min(hi^2,hi/2) + (1/2+min(hi,1/2)) * N/(1+lo-2(z+.001)) * (hi-lo+1e-4) < z^2/2 - .0005
    with N = 1-z (candidate) or 1-z-.001 (exact max by monotonicity).
    Returns (den_positive, holds, slack Fraction)."""
    den = UNIT + L - 2 * (Z + WIDTH)                 # (1+lo-2(z+.001)) * 1e4
    if den <= 0:
        return False, False, None
    num = UNIT - Z if use_candidate_numerator else UNIT - Z - WIDTH
    capmin = min(H * H, 5000 * H)                    # * 1e-8
    pre = 5000 + min(H, 5000)                        # * 1e-4
    lhs2 = 2 * capmin * den + 2 * pre * num * (H - L + 1)   # all * 1/(2e8*den)
    rhs2 = (Z * Z - 10**5) * den
    slack = F(rhs2 - lhs2, 2 * 10**8 * den)          # = z^2/2-.0005 - U
    return True, lhs2 < rhs2, slack


def f_increasing_exact(L, Z):
    # f(z) <= f(z+w)  <=>  (1-z)(1+lo-2z-2w) <= (1-z-w)(1+lo-2z)  <=> w(1-lo) >= 0
    den_lo = UNIT + L - 2 * Z
    den_hi = den_lo - 2 * WIDTH
    return den_hi > 0 and (UNIT - Z) * den_hi <= (UNIT - Z - WIDTH) * den_lo


def run_checks(P):
    rows, out = P["rows"], {}
    dd, beta = P["d"], P["beta"]

    # ---- Case 3 dyadic coverage / progress
    out["c3_rows_nonempty"] = len(rows) >= 1
    out["c3_first_lo_is_0.1"] = bool(rows) and rows[0][0] * 10 <= UNIT
    out["c3_each_lo<hi"] = all(L < H for L, H, _ in rows)
    out["c3_contiguous"] = all(rows[i][1] == rows[i + 1][0] for i in range(len(rows) - 1))
    out["c3_last_hi_is_escape"] = bool(rows) and F(rows[-1][1], UNIT) >= P["escape"]
    nrows = len(rows)
    jmax_stable = nrows - 1          # stable step happens at bucket index >= j
    jmax_escape = nrows
    # ---- Omega / n^2 at depth jmax_stable: (M+1) * 2^j (L0 + n) / n^2 -> (M+1) 2^j / T
    omega = F((P["M"] + 1) * 2**jmax_stable, P["T"])
    out["c3_omega_claim"] = omega < P["omega_claim"]
    # ---- per-row cap
    slacks = []
    ok_den = ok_cap = ok_cap_tight = ok_mono = ok_window = True
    for L, H, Z in rows:
        dp, holds, s = row_cap_int(L, H, Z, True)
        dp2, holds2, _ = row_cap_int(L, H, Z, False)
        ok_den &= dp
        ok_cap &= holds
        ok_cap_tight &= holds2
        ok_mono &= f_increasing_exact(L, Z)
        ok_window &= (2 * Z >= UNIT) and (Z + WIDTH < UNIT)
        if s is not None:
            slacks.append(s)
    out["c3_denominators_positive"] = ok_den
    out["c3_cap_rows_(1-z)_numerator"] = ok_cap
    out["c3_cap_rows_exact_max"] = ok_cap_tight
    out["c3_f_increasing_in_x"] = ok_mono
    out["c3_window_in_upper_half"] = ok_window
    # ---- saving vs prefix: per normalised index saving >= z^2/2 - U - Omega
    prefix = dd / (8 * beta) + beta / 8
    out["c3_prefix_terms"] = (dd / (4 * beta) == (F(1, 2) / (2 * beta)) * dd)
    min_save = min((s + F(1, 2000) - omega) * F(WIDTH, UNIT) for s in slacks) if slacks else F(-1)
    out["c3_saving_beats_prefix_plus_target"] = min_save > prefix + P["target"]
    out["c3_claimed_0.00039"] = (F(1, 2000) - P["omega_claim"]) == F(39, 100000)
    # ---- escape tail: lambda(C) = O(n^2) with |v| <= 2^jmax_escape (L0+n)
    esc = P["escape"]
    out["c3_escape_tail"] = (1 - esc**3) / 6 < SEVEN48 - P["target"]
    out["c3_escape_prefix_quadratic"] = F(2**jmax_escape, P["T"]) < 1   # L_31/n^2 bounded
    coef3_stable = SEVEN48 + prefix - min_save
    coef3_escape = (1 - esc**3) / 6

    # ---- Case 1 (word-cap with dyadic J, D_eps = E)
    Ee, J, mu = P["E"], P["J"], P["mu"]
    out["c1_Deps>=5000"] = Ee >= 5000
    out["c1_100n<=Deps*C"] = Ee * dd >= 100            # C >= d n
    out["c1_mu<=1/1600"] = mu <= F(1, 1600)
    # payment for c in [100d, 1/2]: Lemma (a) gives c/1500 >= 100d/1500
    out["c1_pay_large_c"] = 100 * dd / 1500 >= mu and 100 * dd <= F(1, 2)
    # payment for c in [d, 100d]: S_rat >= c/16 needs c <= 3/23 and c <= 6/17;
    # p <= c^2/2; g(c)=c/16-c^2/2 concave -> min at endpoints
    g = lambda c: c / 16 - c * c / 2
    out["c1_pay_small_c"] = (100 * dd <= F(3, 23) and 100 * dd <= F(6, 17)
                             and min(g(dd), g(100 * dd)) >= mu)
    err = F(3, 10 * Ee) + F(Ee, J)       # theta = (1/J+1/M) E/2 with M = J
    out["c1_error_small"] = err < dd / 1000
    coef1 = SEVEN48 - mu + err
    out["c1_beats_target"] = coef1 < SEVEN48 - P["target"]

    # ---- Case 2 (Borisov Case B with D_eta = T, D_c1 = 50 D_eta = Q)
    D_eta = P["D_eta"]
    D_c1 = 50 * D_eta
    out["c2_D_eta>=1e14"] = D_eta >= 10**14
    out["c2_Dc1_matches_split"] = D_c1 == P["Q"] and F(1, D_c1) == dd
    out["c2_L0_matches_case3"] = D_eta == P["T"]
    R = 38 * D_c1
    out["c2_bernoulli_R"] = 1 + F(R, 38) > D_c1
    cor = F(1, 10000) + F(1, 4000) + F(96, 10000) + (1 - F(58, 100)**3) / 6
    out["c2_corollary_arith"] = cor == F(72049, 500000) and cor < SEVEN48 - F(1, 1000)
    out["c2_band_contradiction"] = (1 + F(95, 100) * F(49, 100) + F(106, 100)) * F(42, 100) > F(106, 100)
    out["c2_two_scale_ratio"] = F(11, 1000) / F(199, 1000) < F(6, 100) and F(1, 10) / F(199, 1000) < F(51, 100)
    out["c2_strip"] = (F(1, 8) - F(499, 1000)**3) / 6 < F(1, 4000)
    out["c2_tail_lt_target"] = SEVEN48 - F(1, 1000) < SEVEN48 - P["target"]
    coef2 = SEVEN48 - F(1, 1000)

    # ---- Bernstein certificates of Lemma rational-payment (used by Case 1)
    for k, v in bernstein_identities(P["bern"]).items():
        out["lemma_payment_" + k] = v
    out["lemma_payment_(i)->c/1500"] = F(5, 81) / (48 * F(17, 9)) == F(5, 7344) and F(5, 7344) >= F(1, 1500)
    out["lemma_payment_(iii)(iv)_floor"] = F(1, 400) >= F(1, 2) / 1500 and K55 >= F(1, 2) / 1500

    # ---- uniform strongly connected coefficient and sink reduction
    worst = max(coef1, coef2, coef3_stable, coef3_escape)
    out["sc_all_cases_below_target"] = worst < SEVEN48 - P["target"]
    out["sc_worst_positive"] = worst > 0   # monotone in s for the sink-SCC step
    return out, dict(coef1=coef1, coef2=coef2, coef3_stable=coef3_stable,
                     coef3_escape=coef3_escape, min_row_slack=min(slacks) if slacks else None,
                     min_window_saving=min_save, prefix=prefix,
                     omega=omega)


# ------------------------------------------------------------ sanity checks
def p_exact(c, x):
    W = F(1, 16) if x <= F(1, 4) else x * (F(1, 2) - x)
    return min(c * c * (F(1, 2) - x), 2 * max(x - c, 0) * W)


def srat(c):
    a = max(F(1, 2), F(17, 12) * c)
    b = (1 + c) / 2
    return (b**3 - a**3) / 6 - c * c * (b - a)


def grid_sanity():
    """Exact grid evaluation (a sanity cross-check, not a proof) of Lemma (a)."""
    worst = None
    for i in range(0, 201):
        c = F(i, 400)
        m = min(srat(c) - p_exact(c, F(j, 400)) for j in range(0, 201))
        r = m - c / 1500
        worst = r if worst is None or r < worst else worst
    return worst >= 0


def novelty():
    # paper: delta = min(delta_sc/2, 1/1000), delta_sc = 1/(2000 D_c1),
    # D_c1 = 50 * 1e14 * 2^(1e8)  -> delta = 1 / (2e19 * 2^(1e8))
    # 1e-20 > delta  <=>  2e19 * 2^(1e8) > 1e20  <=>  2^(1e8) > 5
    return 2**3 > 5   # 2^(1e8) >= 2^3


# -------------------------------------------------------------- controls
def controls(rows):
    C = []

    def ctl(name, target_check, mutate):
        P = base_params(rows)
        mutate(P)
        C.append((name, target_check, P))

    def drop_row(P):
        P["rows"] = P["rows"][:5] + P["rows"][6:]
    ctl("noncontiguous: drop row 6", "c3_contiguous", drop_row)

    def gap(P):
        L, H, Z = P["rows"][10]
        P["rows"][10] = (L + 1, H, Z)
    ctl("noncontiguous: 1-unit gap before row 11", "c3_contiguous", gap)

    def start(P):
        L, H, Z = P["rows"][0]
        P["rows"][0] = (L + 1, H, Z)
    ctl("dyadic coverage: first lo 0.1001", "c3_first_lo_is_0.1", start)

    def short_escape(P):
        P["rows"] = P["rows"][:-2]          # last hi = 0.4988
    ctl("escape boundary below 0.5", "c3_last_hi_is_escape", short_escape)

    def esc_half(P):
        P["escape"] = F(1, 2)
    ctl("escape tail at c=1/2 (no saving)", "c3_escape_tail", esc_half)

    def cap_z(P):
        L, H, Z = P["rows"][20]
        P["rows"][20] = (L, H, Z - 10)
    ctl("cap corrupted: row 21 z-0.001", "c3_cap_rows_(1-z)_numerator", cap_z)

    def cap_z2(P):
        L, H, Z = P["rows"][24]
        P["rows"][24] = (L, H, Z + 10)
    ctl("cap corrupted: row 25 z+0.001", "c3_cap_rows_(1-z)_numerator", cap_z2)

    def cap_hi(P):
        L, H, Z = P["rows"][12]
        P["rows"][12] = (L, H + 30, Z)
        L2, H2, Z2 = P["rows"][13]
        P["rows"][13] = (L2 + 30, H2, Z2)
    ctl("cap corrupted: widen row 13", "c3_cap_rows_(1-z)_numerator", cap_hi)

    def den_bad(P):
        L, H, Z = P["rows"][0]
        P["rows"][0] = (L, H, 5600)
    ctl("cap denominator nonpositive", "c3_denominators_positive", den_bad)

    def deep(P):
        P["rows"] = P["rows"] + [(5010, 5011, 7300), (5011, 5012, 7301)]
    ctl("33 rows: Omega claim breaks", "c3_omega_claim", deep)

    def target_big(P):
        P["target"] = F(1, 10**19)
    ctl("excessive target 1e-19", "sc_all_cases_below_target", target_big)

    def target_huge(P):
        P["target"] = F(1, 1000)
    ctl("excessive target 1e-3", "c2_tail_lt_target", target_huge)

    def mu_big(P):
        P["mu"] = P["d"] / 10
    ctl("Case 1 mu inflated to d/10", "c1_pay_small_c", mu_big)

    def eps_small(P):
        P["E"] = 10
    ctl("Case 1 D_eps < 5000", "c1_Deps>=5000", eps_small)

    def j_small(P):
        P["J"] = 10**4 * P["Q"]
    ctl("Case 1 J too small", "c1_error_small", j_small)

    def deta_small(P):
        P["D_eta"] = 10**13
    ctl("Case 2 D_eta below 1e14", "c2_D_eta>=1e14", deta_small)

    def beta_big(P):
        P["beta"] = F(1, 100)
    ctl("prefix beta=1e-2 too costly", "c3_saving_beats_prefix_plus_target", beta_big)

    def bern_bad(P):
        b = list(P["bern"]["i"])
        b[2] += F(1, 81)
        P["bern"]["i"] = b
    ctl("Bernstein (i) coefficient corrupted", "lemma_payment_i", bern_bad)

    def bern_bad5(P):
        b = list(P["bern"]["v"])
        b[3] -= F(1, 10**9)
        P["bern"]["v"] = b
    ctl("Bernstein (v) coefficient corrupted", "lemma_payment_v", bern_bad5)
    return C


def main():
    default = Path(__file__).resolve().with_name("corank-bands.csv")
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default
    with path.open(newline="") as fh:
        rows = [(int(r["lower"]), int(r["upper"]), int(r["band_start"]))
                for r in csv.DictReader(fh)]
    assert len(rows) == 31, len(rows)

    ok_all = True
    base, info = run_checks(base_params(rows))
    print("== baseline")
    for k, v in base.items():
        print(f"  {'PASS' if v else 'FAIL'}  {k}")
        ok_all &= bool(v)
    gs = grid_sanity()
    print(f"  {'PASS' if gs else 'FAIL'}  lemma_payment_(a)_exact_grid_sanity")
    nv = novelty()
    print(f"  {'PASS' if nv else 'FAIL'}  novelty_1e-20_exceeds_paper_delta")
    ok_all &= gs and nv
    for k, v in info.items():
        print(f"  info {k} = {float(v):.6e}" if v is not None else f"  info {k} = None")
    print(f"  info 7/48 - coef3_stable = {float(SEVEN48 - info['coef3_stable']):.6e}")
    print(f"  info 7/48 - coef1        = {float(SEVEN48 - info['coef1']):.6e}  (target 1e-20)")

    print("== negative controls (each must FAIL its target check)")
    for name, chk, P in controls(rows):
        res, _ = run_checks(P)
        caught = (chk in res) and not res[chk]
        print(f"  {'CAUGHT' if caught else 'MISSED'}  {name}  [{chk}]")
        ok_all &= caught
    print("RESULT:", "ALL OK" if ok_all else "PROBLEM")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
