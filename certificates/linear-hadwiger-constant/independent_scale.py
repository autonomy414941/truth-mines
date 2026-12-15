#!/usr/bin/env python3
"""Independent exact check of a proposed strengthening of
D. Wood, arXiv:2610.10831v2 (chi(G) <= c * had(G)), using only the paper text.

Proposal. Proposition 8.1 uses one bound Gamma for three kinds of sets:
the union U of pieces (Step 1), the union J of pieces (Steps 2-3), and the
core part T of the new branch sets (Step 6). Split it into
  Gamma_S  for U and J, whose order is at most 2*M*tau*t*log^1.5 t, and
  Gamma_L  for T, whose order is at most N_t = 24*tau*M^2*t*log^2 t.
Then Theta = 30t + Gamma_L, sigma = 78t + Gamma_S + Gamma_L,
Psi = (32 + 2*C8.1)t + Gamma_S + Gamma_L + 2.
Gamma_S comes from one more Lemma 5.4 step: (a) = main step 3 of Table 4,
(b) = side step, zeta = 0.3667, T = 1161, plus Lemma 5.6 for small log log b.

All arithmetic is exact (fractions.Fraction); no floating-point value takes
part in any decision, including the premises on e and log(1.6e6), which come
from rational bounds on the exponential series. Inequalities that hold for
all large t are reduced to finitely many exact checks; each reduction is
commented. Exit status 0 iff the premises are proven, the paper's own
numbers are reproduced, the proposal passes every check, and every
adversarial mutation is rejected.
"""
import math
import sys
from dataclasses import dataclass, replace
from fractions import Fraction as Q

M, TAU, C81, XI = Q(10**5), Q("4.56e18"), Q(18000), Q("1e-4")
L_MIN = Q("1.6e6")               # Cor 9.1 / Prop 8.1: log b >= 1.6e6
T_FIN = Q("18.4")                # Thm 1.2 Case 2: log log t >= 18.4
# Claimed premises; each is proven exactly by premise_failures() below.
E_LOW = Q(2718, 1000)            # e > 2.718
E_UP = Q(11, 4)                  # e < 11/4
S_MIN = Q(1264)                  # sqrt(L_MIN) >= 1264
LOGLOG_MIN = Q(14)               # log log b >= log(1.6e6) > 14
T_MIN_81 = Q(10**13)             # Prop 8.1: t >= 10^13
T_MIN_FIN = Q("2.5e9")           # Thm 1.2 Case 2: t >= a0 >= 2.5e9


def exp_series_bounds():
    """Rational lo < e < hi from e = sum_{j>=0} 1/j!.
    lo: the partial sum through j = 7 (every omitted term is positive).
    hi: for j >= 3, j!/6 = 4*5*...*j >= 4^(j-3), so 1/j! <= (1/6)(1/4)^(j-3)
        and e <= 1 + 1 + 1/2 + (1/6)/(1 - 1/4) = 49/18, with equality
        failing for j = 5, so the bound is strict."""
    lo = sum(Q(1, math.factorial(j)) for j in range(8))
    hi = Q(1) + 1 + Q(1, 2) + Q(1, 6) / (1 - Q(1, 4))
    return lo, hi


def premise_failures(e_low=E_LOW, e_up=E_UP, s_min=S_MIN, loglog_min=LOGLOG_MIN,
                     t_min_81=T_MIN_81, t_min_fin=T_MIN_FIN):
    lo, hi = exp_series_bounds()
    checks = [
        (1 <= e_low <= lo, "e > e_low (partial sum through 1/7!)"),
        (hi <= e_up, "e < e_up (geometric tail bound)"),
        (s_min**2 <= L_MIN, "sqrt(1.6e6) >= s_min"),
        # log(1.6e6) > loglog_min  <=  e^loglog_min < 1.6e6  <=  e_up^loglog_min < 1.6e6
        (loglog_min == int(loglog_min) and e_up ** int(loglog_min) < L_MIN,
         "log(1.6e6) > loglog_min via e_up^loglog_min < 1.6e6"),
        # log t >= 1.6e6 and e >= 2 give t >= 2^1600000 >= 2^44
        (e_low >= 2 and L_MIN >= 44 and Q(2) ** 44 >= t_min_81, "t >= t_min_81 in Prop 8.1"),
        # log log t >= 18.4 gives L >= e^18.4 >= e_low^18; t = e^L >= L^3/6
        # (one term of the series) gives t >= a0 = t/L >= L^2/6 >= e_low^36/6
        (T_FIN >= 18 and e_low ** 36 / 6 >= t_min_fin, "t >= a0 >= t_min_fin in Thm 1.2 Case 2"),
    ]
    return [msg for ok, msg in checks if not ok]


_premise_errs = premise_failures()
if _premise_errs:
    raise RuntimeError(f"premise failures: {_premise_errs}")


@dataclass(frozen=True)
class Bound:
    """For real a with log log a >= thr: had(J) < a and v(J) <= a log^exponent a
    imply chi(J) <= const * a."""
    exponent: Q
    const: Q
    thr: Q


def c43(phi):
    return 42 + min(Q("517.5") + 12 * phi, Q("897.5") + 10 * phi)


def lemma54(a, b, zeta, T, betaG):
    """Lemma 5.4 with hypothesis (a) := a and (b) := b. Returns (bound, failures)."""
    conds = [
        (T >= Q("1000.9"), "L5.4: T >= 1000.9"),
        (zeta > 0 and betaG <= 1, "L5.4: zeta > 0, betaG <= 1"),
        ((betaG - 2 * zeta) * T >= 1, "L5.4: (betaG-2zeta)T >= 1"),
        (zeta * T >= 5, "L5.4: zeta*T >= 5"),
        (a.const >= 0, "L5.4: c >= 0"),
        (0 <= b.const <= 10**4, "L5.4: 0 <= Phi <= 1e4"),
        (a.thr <= T, "L5.4(a) threshold <= T"),
        (b.thr <= T - Q("0.1"), "L5.4(b) threshold <= T-0.1"),
        (b.exponent >= betaG, "L5.4(b) exponent >= betaG"),
    ]
    fails = [msg for ok, msg in conds if not ok]
    return Bound(a.exponent + zeta, 2 * a.const + c43(b.const) + XI, T), fails


def schedule():
    """Lemma 5.3 base case and the schedule of Proposition 5.5 (Table 4)."""
    base = Bound(Q("0.49"), Q("4.01"), Q(1160))
    s, fails = {"base": base}, []
    s["side"], f = lemma54(base, base, Q("0.2445"), Q("1160.9"), Q("0.49"))
    fails += f
    prev = base
    for j in range(1, 6):
        prev, f = lemma54(prev, base, Q("0.2445"), Q(1161), Q("0.49"))
        s[f"main{j}"] = prev
        fails += f
    s["final"], f = lemma54(prev, s["side"], Q("0.3667"), Q(1161), Q("0.7345"))
    return s, fails + f


TABLE4 = {"side": ("0.7345", "615.6401", "1160.9"), "main1": ("0.7345", "615.6401", "1161"),
          "main2": ("0.979", "1838.9003", "1161"), "main3": ("1.2235", "4285.4207", "1161"),
          "main4": ("1.468", "9178.4615", "1161"), "main5": ("1.7125", "18964.5431", "1161"),
          "final": ("2.0792", "45024.9873", "1161")}


def coverage(tag, B, gamma, factor, power, use56):
    """Every induced subgraph of a graph with no K_b minor, log b >= 1.6e6, of
    order <= factor * b * log^power b, must have chi <= gamma * b."""
    fails, gap = [], B.exponent - power
    # (log b)^gap = e^(gap*loglog b) >= e^(gap*thr) >= 2.718^floor(gap*thr)
    if gap <= 0:
        fails.append(f"{tag}: bootstrap exponent {fmt(B.exponent)} <= {fmt(power)}")
    elif E_LOW ** math.floor(gap * B.thr) < factor:
        fails.append(f"{tag}: log^{fmt(gap)} b < order factor at log log b = thr")
    if B.const > gamma:
        fails.append(f"{tag}: bootstrap const {B.const} > claimed {gamma} (const)")
    if B.thr > LOGLOG_MIN:   # range log(1.6e6) <= log log b < thr needs Lemma 5.6
        if not use56:
            fails.append(f"{tag}: no bound for log log b below {fmt(B.thr)}")
        else:
            if Q("144.4") + 4 * B.thr > gamma:
                fails.append(f"{tag}: Lemma 5.6 bound exceeds claimed {gamma}")
            # Lemma 5.6 needs order <= N_b: factor*L^power <= 24 tau M^2 L^2
            if power > 2 or factor > 24 * TAU * M * M * S_MIN ** int(2 * (2 - power)):
                fails.append(f"{tag}: order exceeds N_b, Lemma 5.6 not applicable")
    return fails


def poly_nonneg(p, s0):
    """p(s) = sum p[i] s^i >= 0 for all s >= s0? Taylor shift to s0, then all
    shifted coefficients >= 0 is sufficient; p(s0) < 0 is a counterexample."""
    sh = [sum(Q(math.comb(j, i)) * p[j] * s0 ** (j - i) for j in range(i, len(p)))
          for i in range(len(p))]
    if sh[0] < 0:
        return "violated at log t = 1.6e6"
    return None if all(c >= 0 for c in sh) else "not proven"


def padd(*ps):
    n = max(len(p) for p in ps)
    return [sum((p[i] if i < len(p) else 0) for p in ps) for i in range(n)]


@dataclass(frozen=True)
class Proposal:
    short_a: str = "main3"
    short_b: str = "side"
    short_zeta: Q = Q("0.3667")
    short_T: Q = Q(1161)
    short_betaG: Q = Q("0.7345")
    gamma_S: Q = Q("15666.7425")          # Gamma_S / t
    short_cap: Q = Q(2)                   # short order <= short_cap*M*tau*t*log^1.5 t
    long_bound: str = "final"
    gamma_L: Q = Q("45024.9873")          # Gamma_L / t (Corollary 5.7)
    use_lemma56: bool = True
    classes: tuple = (("U", "S"), ("J", "S"), ("T", "L"))
    # linear forms: coefficients of (t, Gamma_S, Gamma_L, 1)
    sigma: tuple = (78, 1, 1, 0)
    psi: tuple = (32 + 2 * 18000, 1, 1, 2)
    theta: tuple = (30, 0, 1, 0)
    K: object = None                      # claimed integer constant, None = least valid


PAPER = Proposal(classes=(("U", "L"), ("J", "L"), ("T", "L")), gamma_S=Q("45024.9873"),
                 sigma=(78, 0, 2, 0), psi=(36032, 0, 2, 2), theta=(30, 0, 1, 0))


def lin(*c):
    return tuple(Q(x) for x in c)


def sub(*fs, signs=None):
    signs = signs or [1] + [-1] * (len(fs) - 1)
    return tuple(sum(s * f[i] for s, f in zip(signs, fs)) for i in range(4))


def scale(c, f):
    return tuple(Q(c) * x for x in f)


def prop81_checks(p):
    """Every chromatic-number estimate of the proof of Prop 8.1 that involves Gamma."""
    t, gs, gl, one = lin(1, 0, 0, 0), lin(0, 1, 0, 0), lin(0, 0, 1, 0), lin(0, 0, 0, 1)
    g = {"S": gs, "L": gl}
    cls = dict(p.classes)
    sig, psi, th = lin(*p.sigma), lin(*p.psi), lin(*p.theta)
    k, d, mu = scale(12, t), scale(C81, t), scale(Q("1.0001"), t)
    cor33 = sub(scale(Q("36.75"), t), scale(Q("3.0625"), one))   # 3.0625(k-1)
    G_U, G_J, G_T = g[cls["U"]], g[cls["J"]], g[cls["T"]]
    return [  # (name, form that must be >= 0 (or > 0 if strict), strict)
        ("n=0: Psi >= 3.0625(k-1)", sub(psi, cor33), False),
        ("n=0 (I5): Theta >= 2k", sub(th, scale(2, k)), False),
        ("Step 1: Psi-Theta-mu' > 2d+Gamma_U", sub(psi, th, mu, scale(2, d), G_U), True),
        ("Step 3: Psi-Theta-24t-Gamma_J >= 3.0625(k-1)", sub(psi, th, scale(24, t), G_J, cor33), False),
        ("Step 3: sigma >= Theta+24t+Gamma_J+2k", sub(sig, th, scale(24, t), G_J, scale(2, k)), False),
        ("Step 7 extraction: Psi-6t-Gamma_T >= 3.0625(k-1)", sub(psi, scale(6, t), G_T, cor33), False),
        ("Step 7 (I5): Theta >= 6t+Gamma_T+2k", sub(th, scale(6, t), G_T, scale(2, k)), False),
        ("Step 7 Case 1: sigma >= Theta+k", sub(sig, th, k), False),
        ("second conclusion: Psi >= sigma", sub(psi, sig), False),
    ]


def holds(form, strict, gS=None, gL=None):
    """form >= 0 (or > 0) for all t >= 1e13 and all Gamma_S, Gamma_L >= 0
    (abstract), or with Gamma_S = gS*t, Gamma_L = gL*t (concrete)."""
    ct, cs, cl, c1 = form
    if gS is not None:
        ct, cs, cl = ct + cs * gS + cl * gL, 0, 0
    if cs < 0 or cl < 0 or ct < 0:
        return False
    v = ct * T_MIN_81 + c1
    return v > 0 if strict else v >= 0


def verify(p):
    s, fails = schedule()
    info = {}
    used = {c for _, c in p.classes}
    caps = {"S": (p.short_cap * M * TAU, Q(3, 2)), "L": (24 * TAU * M * M, Q(2))}
    if "S" in used:
        if p.short_a not in s or p.short_b not in s:
            return ["unknown bootstrap step"], info
        B, f = lemma54(s[p.short_a], s[p.short_b], p.short_zeta, p.short_T, p.short_betaG)
        fails += f
        info["short bound"] = B
        fails += coverage("short", B, p.gamma_S, *caps["S"], p.use_lemma56)
    fails += coverage("long", s[p.long_bound], p.gamma_L, *caps["L"], p.use_lemma56)
    # set orders in units of tau*t*log t, as polynomials in s = sqrt(log t);
    # n <= r = ceil(M s) <= M s + 1
    sizes = {"U": [0, M], "J": [1, M], "T": [6, 12 * M, 6 * M * M]}
    cappoly = {"S": [0, p.short_cap * M], "L": [0, 0, 24 * M * M]}
    for X, c in p.classes:
        r = poly_nonneg(padd(cappoly[c], [-x for x in sizes[X]]), S_MIN)
        if r:
            fails.append(f"size: |{X}| <= cap of class {c} {r}")
    if "S" in used:   # short sets must also fit N_t (needed by Lemma 5.6)
        r = poly_nonneg(padd(cappoly["L"], [-x for x in cappoly["S"]]), S_MIN)
        if r:
            fails.append(f"size: short cap <= N_t {r}")
    for name, form, strict in prop81_checks(p):
        if not holds(form, strict):
            fails.append(f"Prop 8.1 abstract: {name}")
        if not holds(form, strict, p.gamma_S, p.gamma_L):
            fails.append(f"Prop 8.1 concrete: {name}")
    # Section 9: Cor 9.1 with Gamma_S = gamma_S*b, Gamma_L = gamma_L*b
    ev = lambda f: Q(f[0]) + Q(f[1]) * p.gamma_S + Q(f[2]) * p.gamma_L
    if p.sigma[3] != 0:
        fails.append("sigma has a constant term")
    phi = ev(p.sigma)                       # sigma_b = phi * b <= 2 phi a
    # Lambda'_9.2 = lam_p + psi_1/t: Psi_b + sigma_b = lam_p*b + psi_1 <= lam_p*t + psi_1
    lam_p = phi + ev(p.psi)                 # coefficient of t in Lambda'_9.2 * t
    lam0 = Q("897.5") + 10 * phi            # uneven scheme, as in Lemma 9.2
    c12 = Q(1, 10) + 42 + lam0 + lam_p
    sec9 = [
        (lam0 >= Q("137.5") + 17, "Lemma 9.2: Lambda >= 137.5 + 17"),
        ((760 + 6 * phi - 700) * 10 - 16 >= 0 and 760 + 6 * phi >= 700, "Lemma 9.2 Step 7b: >= 700a"),
        (lam0 >= 64, "Thm 1.2: Lambda >= 64"),
        (2500 * lam0 <= T_MIN_FIN - 4, "Thm 1.2: a0-4 >= 2500 Lambda0 (eta*Lambda0 <= 0.002)"),
        (Q(p.psi[3]) >= 0, "Psi constant term >= 0"),
    ]
    fails += [m for ok, m in sec9 if not ok]

    def k_ok(K):
        return (K - c12 - Q("0.002")) * T_MIN_FIN >= K + 2 and K > c12 + Q("0.002") \
            and (K - 600000) * 10**6 >= 600001 and 2 * (K - 60060) >= 60061

    K = math.floor(c12 + Q("0.002")) + 1
    while not k_ok(K):
        K += 1
    if p.K is not None and not k_ok(Q(p.K)):
        fails.append(f"final integer constant {p.K} invalid (least valid {K})")
    info.update(phi=phi, lam0=lam0, lam_p=lam_p, psi1=Q(p.psi[3]), c12=c12,
                K=p.K if p.K is not None else K)
    return fails, info


def fmt(x):
    """Exact decimal rendering of a terminating rational, else n/d."""
    x = Q(x)
    for k in range(13):
        if (x * 10**k).denominator == 1:
            n = abs(int(x * 10**k))
            digits = f"{n:0{k + 1}d}"
            body = f"{digits[:-k]}.{digits[-k:]}" if k else digits
            return ("-" if x < 0 else "") + body
    return str(x)


def render_form(f):
    """Render coefficients of (t, Gamma_S, Gamma_L, 1) as a linear form."""
    terms = []
    for c, unit in zip(f, ("t", " Gamma_S", " Gamma_L", "")):
        c = Q(c)
        if c == 0:
            continue
        coef = "" if (c == 1 and unit) else fmt(c)
        terms.append(f"{coef}{unit}".strip())
    return " + ".join(terms) if terms else "0"


def describe(change):
    """Render a mutation from its actual values, so labels cannot drift."""
    parts = []
    for key, val in change.items():
        if key in ("sigma", "psi", "theta"):
            parts.append(f"{key} = {render_form(val)}")
        elif key == "classes":
            parts.append("classes " + ", ".join(f"{x}:{c}" for x, c in val))
        elif isinstance(val, (Q, int)) and not isinstance(val, bool):
            parts.append(f"{key} = {fmt(val)}")
        else:
            parts.append(f"{key} = {val}")
    return "; ".join(parts)


# (description, change to the proposal, tag that a failure message must contain)
MUTATIONS = [
    ("short step from main step 2", dict(short_a="main2"), "exponent"),
    ("short step with the main-step increment", dict(short_zeta=Q("0.2445")), "exponent"),
    ("Gyarfas graphs by base case with zeta_f", dict(short_b="base", short_betaG=Q("0.49")), "(betaG-2zeta)T"),
    ("Gyarfas graphs by main step 1 (threshold too high)", dict(short_b="main1"), "L5.4(b) threshold"),
    ("Gyarfas graphs by main step 5 (Phi too large)", dict(short_b="main5"), "Phi <= 1e4"),
    ("short step at the side-step threshold", dict(short_T=Q("1160.9")), "L5.4(a) threshold"),
    ("claimed Gamma_S drops xi", dict(gamma_S=Q("15666.7424")), "(const)"),
    ("no Lemma 5.6 fallback below the bootstrap threshold", dict(use_lemma56=False), "no bound"),
    ("short cap without the factor 2", dict(short_cap=Q(1)), "size: |J|"),
    ("core T charged to Gamma_S", dict(classes=(("U", "S"), ("J", "S"), ("T", "S")),
                                       theta=(30, 1, 0, 0)), "size: |T|"),
    ("Theta charged to Gamma_S while T stays long", dict(theta=(30, 1, 0, 0)), "Step 7 (I5)"),
    ("Theta without 2k = 24t", dict(theta=(6, 0, 1, 0)), "Step 7 (I5)"),
    ("sigma with two copies of Gamma_S", dict(sigma=(78, 2, 0, 0)), "Step 3: sigma"),
    ("sigma without one k = 12t", dict(sigma=(66, 1, 1, 0)), "Step 3: sigma"),
    ("Psi with two copies of Gamma_S", dict(psi=(36032, 2, 0, 2)), "Step 7 extraction"),
    ("Psi without 2t + 2", dict(psi=(36030, 1, 1, 0)), "Step 1"),
    ("U charged to Gamma_L but Psi keeps Gamma_S", dict(classes=(("U", "L"), ("J", "S"), ("T", "L"))), "Step 1"),
    ("long Gamma_L from main step 5", dict(long_bound="main5", gamma_L=Q("18964.5431")), "long: bootstrap exponent"),
]

# False claims about the premises; premise_failures() must reject each one.
PREMISE_MUTATIONS = [
    ("e lower bound above e = 2.71828...", dict(e_low=Q("2.7183"))),
    ("e upper bound below e", dict(e_up=Q("2.718"))),
    ("log(1.6e6) = 14.28... claimed > 15", dict(loglog_min=Q(15))),
    ("sqrt(1.6e6) = 1264.9... claimed >= 1265", dict(s_min=Q(1265))),
]


def main():
    ok = True
    pre = premise_failures()
    lo, hi = exp_series_bounds()
    print(f"premises: e in ({fmt(E_LOW)}, {fmt(E_UP)}) via {lo} < e < {hi}; "
          f"(11/4)^14 = {fmt(E_UP ** 14)} < 1600000 so log(1.6e6) > {fmt(LOGLOG_MIN)}; "
          f"failures = {pre if pre else 'none'}")
    ok &= not pre

    s, f = schedule()
    for name, (e, c, thr) in TABLE4.items():
        if (s[name].exponent, s[name].const, s[name].thr) != (Q(e), Q(c), Q(thr)):
            print(f"FAIL Table 4 mismatch at {name}: {s[name]}")
            ok = False
    if f:
        print("FAIL schedule conditions:", f)
        ok = False
    print("Table 4 reproduced:", ok)

    pf, pi = verify(PAPER)
    paper_ok = not pf and pi["c12"] == Q("1118429.2952") and pi["K"] == 1118430
    print(f"paper original: c1.2 = {fmt(pi['c12'])}, K = {pi['K']}, failures = {pf if pf else 'none'}")
    ok &= paper_ok

    bf, bi = verify(Proposal())
    B = bi["short bound"]
    print(f"short bound: exponent {fmt(B.exponent)}, const {fmt(B.const)}, threshold {fmt(B.thr)}")
    print(f"proposal: sigma_b = {fmt(bi['phi'])} b;  Lambda0 = {fmt(bi['lam0'])};  "
          f"Lambda'_9.2 = {fmt(bi['lam_p'])} + {fmt(bi['psi1'])}/t, "
          f"i.e. Lambda'_9.2 * t = {fmt(bi['lam_p'])} t + {fmt(bi['psi1'])}")
    print(f"proposal: c1.2 = {bi['c12']} = {fmt(bi['c12'])}, least integer constant K = {bi['K']}")
    print("proposal failures:", bf if bf else "none")
    ok &= not bf and B.const == Q("15666.7425") and B.exponent == Q("1.5902")

    cases = [("paper original with one copy of Gamma in sigma", PAPER, dict(sigma=(78, 0, 1, 0)), None)]
    cases += [(n, Proposal(), c, tag) for n, c, tag in MUTATIONS]
    cases.append(("final integer = least valid - 1", Proposal(), dict(K=bi["K"] - 1), "final integer"))
    caught = 0
    for name, base, change, tag in cases:
        mf, _ = verify(replace(base, **change))
        hit = bool(mf) if tag is None else any(tag in m for m in mf)
        caught += hit
        print(f"[{'rejected' if hit else 'NOT CAUGHT'}] {name} [{describe(change)}]: {mf[:2]}")
    for name, change in PREMISE_MUTATIONS:
        mf = premise_failures(**change)
        caught += bool(mf)
        print(f"[{'rejected' if mf else 'NOT CAUGHT'}] premise: {name} [{describe(change)}]: {mf}")
    total = len(cases) + len(PREMISE_MUTATIONS)
    ok &= caught == total
    print(f"mutations rejected: {caught}/{total}")
    print("OVERALL:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
