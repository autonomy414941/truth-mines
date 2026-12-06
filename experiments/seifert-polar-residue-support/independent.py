#!/usr/bin/env python3
"""
Clean-room exact verifier for the genus-zero signed-sum term Z_1 of Hansen (2005),
eq. (Zpolarsing) in the theorem for Seifert Euler number E != 0, off signed integer walls.

Usage: python3 -E -B -O <this file>          (no arguments)
Exit status 0: every check passed. Each failed check prints a FAIL line; the exit status is then 1.
Standard library only. All pass/fail decisions use integers and Fractions.

Formula under test (eq. Zpolarsing; base S^2, so a_eps*g = 0 and the sine power is n - 2)
  Z_1(r) = -(pi i/(-2)^n) sum_{mu' in {+-1}^n} sum_{p in Z, 0 <= p <= |a|} sign(a)/(Sym(p) Sym(p-|a|))
           * Res_{z=0}[ exp(i pi r E z^2/2 + 2 pi i r sign(a)(p-|a|) z) / sin^(n-2)(pi z)
                        * prod_j mu'_j sin(2 pi (rho_j n'_j/alpha_j - z mu'_j/(2 alpha_j))) ],
  a = sum_j mu'_j n'_j/alpha_j,   Sym(x) = 2 if x = 0 else 1,   alpha_j sigma_j - beta_j rho_j = 1.

Setting
  Orientable base of genus 0 and non-normalized invariants with beta_0 = 0, so
  E = -sum_j beta_j/alpha_j. Every family below has E != 0 and n >= 3. All labels (l, n') of I_2
  are enumerated: l in {0,1}, n'_j in Z + l beta_j/2, 0 <= n'_j <= alpha_j/2.

  SU(2) class product. With beta_0 = 0 the genus-zero condition (genus0condition') reads
  prod_j g_j exp(2 pi i n'_j/alpha_j) g_j^-1 = 1. Its j-th factor ranges over the conjugacy class
  C(t_j) of diag(e^{i pi t_j}, e^{-i pi t_j}), t_j = 2 n'_j/alpha_j in [0, 1]. C(0) = {+1} and
  C(1) = {-1} are the central classes; m counts the noncentral ones. The label is feasible when
  C(t_1)...C(t_n) contains 1. Otherwise the solution set of the condition is empty.

  Signed integer wall: sum_j mu'_j n'_j/alpha_j is an integer for some mu' in {+-1}^n.

Claim checked on every label off all signed integer walls
  (V) infeasible => Z_1 is the zero polynomial in r;
  (D) feasible   => Z_1 is a polynomial in r of exact degree m - 3.

Exact evaluation
  With u = pi z (so Res_z = Res_u / pi) and both exponentials expanded,
    Z_1(r) = sum_{q,t,c >= 0, 2q+t+c = n-3} P(q,t) r^(q+t) pi^(-q) K(t,c),
    P(q,t) = -(i/(-2)^n) (iE/2)^q/q! (2i)^t/t!,
    K(t,c) = sum_mu' S_mu'(t) [u^c]( sigma_mu'(u) (u/sin u)^(n-2) ),
    S_mu'(t) = sum_p sign(a)/(Sym(p) Sym(p-|a|)) (sign(a)(p-|a|))^t          (the signed sums),
    sigma_mu'(u) = prod_j [ mu'_j lambda_j cos(u/alpha_j) - kappa_j sin(u/alpha_j) ],
    lambda_j = sin(theta_j), kappa_j = cos(theta_j), theta_j = 2 pi rho_j n'_j/alpha_j.
  Taking the cosine part for j in J and the sine part for j not in J gives
    K(t,c) = sum_J Lambda_J B_J(t) Gamma_J(c),
    Lambda_J = prod_{j in J} lambda_j prod_{j not in J} (-kappa_j),
    B_J(t) = sum_mu' (prod_{j in J} mu'_j) S_mu'(t)            (a Walsh transform of the signed sums),
    Gamma_J(c) = [u^c] prod_{j in J} cos(u/alpha_j) prod_{j not in J} sin(u/alpha_j) (u/sin u)^(n-2).
  The signed sums are computed as integers 4 D^t S_mu'(t) with D = 2 lcm(alpha_j). Gamma is an exact
  rational series. lambda_j and kappa_j stay formal trigonometric constants once the exact facts
  lambda_j = 0, kappa_j = +-1 (theta_j in pi Z) and kappa_j = 0, lambda_j = +-1
  (theta_j in pi/2 + pi Z) are inserted. Every constant left is nonzero.

  Certification. pi is transcendental and every lambda_j, kappa_j is algebraic, so the coefficient
  of r^d vanishes iff the algebraic coefficient A_{d,q} of every pi^(-q) vanishes. An A_{d,q} whose
  formal monomials all vanish is certified zero. One with a single monomial (a nonzero rational times
  nonzero sines and cosines) is certified nonzero. Anything else is "uncertified" and fails the run.

What the tests verify
  T1  Class-product feasibility by two independent exact criteria: (A) an interval recursion from
      the two-class product rule in SU(2), and (B) the odd-subset inequalities. Both must reproduce
      hand-derived cases, agree on an angle grid, and agree on every label of every family.
  T2  Hand-computed signed sums B_nc(m-3) and feasibility for four checks (direct sum and Walsh
      path). Then claim (V)/(D) on every off-wall label of six families. Side checks on every label:
      lambda_j = 0 exactly at central classes, and the formal degree of Z_1 is at most m - 3.
  T3  Coverage: infeasible m >= 3 labels with a central +1 and with a central -1; feasible labels
      with +1, with -1, with both; a noncentral class with kappa_j = 0; feasible m = 3, 4, 5, 6.
  T4  Negative controls. Each must produce at least one certified violation: (a) Sym weights
      dropped from Z_1, (b) the sign(a) prefactor dropped, (c) a feasibility rule ignoring central
      labels, (d) m counting -1 classes as noncentral, (e) m = n, (f) the claim applied on walls.
"""

import math
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

FAILURES = []
MAX_PRINTED_FAILURES = 25


def check(cond, what):
    """Record a failed check. (No assert: python3 -O strips assert statements.)"""
    if not cond:
        FAILURES.append(what)
        if len(FAILURES) <= MAX_PRINTED_FAILURES:
            print("FAIL", what)
    return cond


def sign(x):
    return (x > 0) - (x < 0)


def popcount(x):
    return x.bit_count()


def bump(counter, key):
    counter[key] = counter.get(key, 0) + 1


# ------------------------------------------------------------------ exact power series in u

def series_mul(a, b, order):
    out = [F(0)] * (order + 1)
    for i, x in enumerate(a[:order + 1]):
        if x:
            for j, y in enumerate(b[:order + 1 - i]):
                out[i + j] += x * y
    return out


def sin_series(c, order):
    """Taylor coefficients of sin(c u)."""
    return [F((-1) ** (k // 2)) * c ** k / math.factorial(k) if k % 2 else F(0)
            for k in range(order + 1)]


def cos_series(c, order):
    """Taylor coefficients of cos(c u)."""
    return [F((-1) ** (k // 2)) * c ** k / math.factorial(k) if k % 2 == 0 else F(0)
            for k in range(order + 1)]


def u_over_sin_u_power(power, order):
    """Taylor coefficients of (u / sin u)^power."""
    sinc = [F((-1) ** (k // 2), math.factorial(k + 1)) if k % 2 == 0 else F(0)
            for k in range(order + 1)]                                   # sin(u)/u
    inv = [F(1)] + [F(0)] * order
    for k in range(1, order + 1):
        inv[k] = -sum((sinc[i] * inv[k - i] for i in range(1, k + 1)), F(0))
    out = [F(1)] + [F(0)] * order
    for _ in range(power):
        out = series_mul(out, inv, order)
    return out


# ------------------------------------------------------------------ SU(2) class products

def feasible_by_interval(ks, L):
    """(A) Is 1 in C(k_1/L) C(k_2/L) ... ?  C(t) is the class of diag(e^{i pi t}, e^{-i pi t}).
    Two-class rule: as unit quaternions g = cos(pi s) + sin(pi s) u, h = cos(pi t) + sin(pi t) v
    (u, v unit imaginary), Re(gh) = cos(pi s) cos(pi t) - sin(pi s) sin(pi t) <u, v>, and <u, v>
    takes every value in [-1, 1]. So gh meets exactly the classes C(w) with
    |s - t| <= w <= min(s + t, 2 - s - t). A product of classes is connected, so it meets an
    interval [lo, hi] of classes. Fold the classes in one at a time (integers, units of pi/L)."""
    lo = hi = 0                                        # empty product: {1} = C(0)
    for t in ks:
        new_lo = 0 if lo <= t <= hi else min(abs(lo - t), abs(hi - t))
        if lo <= L - t <= hi:
            new_hi = L
        else:
            new_hi = max(min(w + t, 2 * L - w - t) for w in (lo, hi))
        lo, hi = new_lo, new_hi
    return lo == 0


def feasible_by_odd_subsets(ks, L):
    """(B) 1 is in C(t_1)...C(t_r) iff for every subset S of odd size
    sum_{j in S} t_j - sum_{j not in S} t_j <= |S| - 1      (t_j = k_j / L)."""
    total = sum(ks)
    for S in range(1 << len(ks)):
        size = popcount(S)
        if size % 2:
            inside = sum(k for j, k in enumerate(ks) if S >> j & 1)
            if 2 * inside - total > (size - 1) * L:
                return False
    return True


# ------------------------------------------------------------------ Seifert data and labels

class Family:
    """Seifert manifold (o; 0 | beta_0 = 0; (alpha_1, beta_1), ..., (alpha_n, beta_n))."""

    def __init__(self, pairs):
        self.pairs = tuple(pairs)
        self.n = n = len(pairs)
        self.name = "".join(f"({a},{b})" for a, b in pairs)
        self.rho = []
        for a, b in pairs:
            check(a >= 1 and math.gcd(a, b) == 1, f"{self.name}: invalid pair ({a},{b})")
            rho = (-pow(b, -1, a)) % a if a > 1 else 0
            check((1 + b * rho) % a == 0, f"{self.name}: sigma not integral for ({a},{b})")
            self.rho.append(rho)
        self.E = -sum(F(b, a) for a, b in pairs)
        check(self.E != 0, f"{self.name}: E = 0 lies outside the E != 0 theorem")
        check(n >= 3, f"{self.name}: (Zpolar) needs n + a_eps g - 2 > 0")
        self.L = 1
        for a, _ in pairs:
            self.L = self.L * a // math.gcd(self.L, a)
        self.D = 2 * self.L                 # every a = sum mu'_j n'_j/alpha_j lies in (1/D) Z
        top = n - 3                         # the residue is the coefficient of u^(n-3)
        base = u_over_sin_u_power(n - 2, top)
        gamma = []
        for J in range(1 << n):
            ser = base
            for j, (a, _) in enumerate(pairs):
                part = cos_series if J >> j & 1 else sin_series
                ser = series_mul(ser, part(F(1, a), top), top)
            gamma.append(ser)
        # slot (d, q) <-> r^d pi^-q, fed by t = d - q and c = n - 3 - 2q - t
        self.slots, self.factor = {}, {}
        for t in range(top + 1):
            for c in range(top - t + 1):
                if (top - t - c) % 2:
                    continue
                q = (top - t - c) // 2
                pref = (F(-1) / F(-2) ** n * (self.E / 2) ** q / math.factorial(q)
                        * F(2) ** t / math.factorial(t))
                dq = (q + t, q)
                self.slots[dq] = (t, c)
                self.factor[dq] = [pref * gamma[J][c] / (4 * self.D ** t)
                                   for J in range(1 << n)]

    def labels(self):
        """All (l, n') in I_2."""
        for l in (0, 1):
            choices = []
            for a, b in self.pairs:
                v = F(l * b, 2) - (l * b) // 2          # 0 or 1/2
                vals = []
                while v <= F(a, 2):
                    vals.append(v)
                    v += 1
                choices.append(vals)
            for nprime in product(*choices):
                yield Label(self, l, nprime)


class Label:
    """A label (l, n') with its SU(2) class data and the exact facts about lambda_j, kappa_j."""

    def __init__(self, fam, l, nprime):
        self.fam, self.l, self.nprime = fam, l, tuple(F(v) for v in nprime)
        L = fam.L
        # class angle t_j = 2 n'_j/alpha_j = k_j/L (units of pi); n'_j/alpha_j = k_j/D
        self.k = [int(2 * v) * (L // a) for v, (a, _) in zip(self.nprime, fam.pairs)]
        self.n_plus = sum(k == 0 for k in self.k)
        self.n_minus = sum(k == L for k in self.k)
        self.m = fam.n - self.n_plus - self.n_minus
        self.nc = sum(1 << j for j, k in enumerate(self.k) if 0 < k < L)
        self.feasible = feasible_by_interval(self.k, L)
        self.feasible_b = feasible_by_odd_subsets(self.k, L)
        self.on_wall = any(
            sum(-k if mask >> j & 1 else k for j, k in enumerate(self.k)) % fam.D == 0
            for mask in range(1 << fam.n))
        self.sin0 = self.cos0 = self.generic = 0
        self.fixed_sign = 1
        for j, ((a, _), rho, v) in enumerate(zip(fam.pairs, fam.rho, self.nprime)):
            phi = 2 * rho * v / a                              # theta_j / pi
            if phi.denominator == 1:                           # lambda_j = 0, kappa_j = (-1)^phi
                self.sin0 |= 1 << j
                self.fixed_sign *= -((-1) ** (phi.numerator % 2))
            elif (phi - F(1, 2)).denominator == 1:             # kappa_j = 0, lambda_j = +-1
                self.cos0 |= 1 << j
                self.fixed_sign *= (-1) ** ((phi - F(1, 2)).numerator % 2)
            else:
                self.generic |= 1 << j

    def __str__(self):
        return f"{self.fam.name} l={self.l} n'=({','.join(str(v) for v in self.nprime)})"


# ------------------------------------------------------------------ exact Z_1

def weight4_true(s, p_is_zero, p_is_abs_a):
    """4 sign(a) / (Sym(p) Sym(p - |a|)) as an integer."""
    return 4 * s // ((2 if p_is_zero else 1) * (2 if p_is_abs_a else 1))


def weight4_without_sym(s, p_is_zero, p_is_abs_a):
    """Negative control (a): both Sym factors replaced by 1."""
    return 4 * s


def weight4_without_sign(s, p_is_zero, p_is_abs_a):
    """Negative control (b): the prefactor sign(a) replaced by 1."""
    return 4 // ((2 if p_is_zero else 1) * (2 if p_is_abs_a else 1))


def signed_sums(ks, D, t_max, weight4):
    """rows[mask][t] = 4 D^t S_mu'(t) (an integer); bit j of mask is set iff mu'_j = -1.
    S_mu'(t) = sum_{p in Z, 0 <= p <= |a|} sign(a)/(Sym(p) Sym(p-|a|)) (sign(a)(p - |a|))^t,
    a = A/D with A = sum_j mu'_j k_j."""
    rows = []
    for mask in range(1 << len(ks)):
        A = sum(-k if mask >> j & 1 else k for j, k in enumerate(ks))
        s, abs_a = sign(A), abs(A)
        row = [0] * (t_max + 1)
        for p in range(abs_a // D + 1):
            w4 = weight4(s, p == 0, p * D == abs_a)
            base, power = s * (p * D - abs_a), 1
            for t in range(t_max + 1):
                row[t] += w4 * power
                power *= base
        rows.append(row)
    return rows


def walsh(values):
    """out[J] = sum_mask (-1)^popcount(J & mask) values[mask] = sum_mu' prod_{j in J} mu'_j values."""
    v, h = list(values), 1
    while h < len(v):
        for i in range(0, len(v), 2 * h):
            for k in range(i, i + h):
                v[k], v[k + h] = v[k] + v[k + h], v[k] - v[k + h]
        h *= 2
    return v


def z1_table(label, weight4=weight4_true):
    """Exact Z_1 as {(d, q): {J: b}}: the coefficient of r^d pi^-q is
    i^(1+d) * sum_J factor[d,q][J] * b * Lambda_J, with b = 4 D^t B_J(t) an integer."""
    fam = label.fam
    top = fam.n - 3
    rows = signed_sums(label.k, fam.D, top, weight4)
    walsh_t = [walsh([row[t] for row in rows]) for t in range(top + 1)]
    table = {}
    for dq, (t, c) in fam.slots.items():
        factor, b_t = fam.factor[dq], walsh_t[t]
        table[dq] = {J: b_t[J] for J in range(1 << fam.n) if factor[J] and b_t[J]}
    return table


def reduce_formal(label, table):
    """Insert the exact facts about lambda_j, kappa_j. Returns {(d, q): {key: Fraction}}, where key
    is the bitmask of generic j contributing lambda_j (the other generic j contribute kappa_j).
    Distinct keys are distinct monomials in nonzero formal constants."""
    out = {}
    for dq, entries in table.items():
        factor = label.fam.factor[dq]
        red = {}
        for J, b in entries.items():
            if (J & label.sin0) or (J & label.cos0) != label.cos0:
                continue                         # Lambda_J has a factor lambda_j = 0 or kappa_j = 0
            sgn = label.fixed_sign * (-1) ** popcount(label.generic & ~J)
            key = J & label.generic
            red[key] = red.get(key, 0) + sgn * factor[J] * b
        out[dq] = {key: val for key, val in red.items() if val}
    return out


def degree_info(reduced):
    """('zero', None), ('certified', degree) or ('uncertified', top formal degree) of Z_1 in r."""
    live = {dq: red for dq, red in reduced.items() if red}
    if not live:
        return "zero", None
    top = max(d for d, _ in live)
    if any(len(red) == 1 for (d, _), red in live.items() if d == top):
        return "certified", top
    return "uncertified", top


def assess(reduced, feasible, m):
    """Verdict of claim (V)/(D) on one label: 'holds', 'violated' or 'uncertified'."""
    kind, deg = degree_info(reduced)
    if not feasible:
        return {"zero": "holds", "certified": "violated", "uncertified": "uncertified"}[kind]
    if kind == "zero":
        return "violated"
    if kind == "uncertified":
        return "violated" if deg < m - 3 else "uncertified"
    return "holds" if deg == m - 3 else "violated"


def leading_signed_sum(label, weight4=weight4_true):
    """B_nc(m-3) = sum_mu' (prod_{j noncentral} mu'_j) S_mu'(m-3), summed directly over mu'."""
    t = label.m - 3
    rows = signed_sums(label.k, label.fam.D, t, weight4)
    total = sum((-1) ** popcount(mask & label.nc) * row[t] for mask, row in enumerate(rows))
    return F(total, 4 * label.fam.D ** t)


# ------------------------------------------------------------------ test data

FAMILY_PAIRS = [
    [(2, 1), (3, 1), (7, 1)],
    [(2, 1), (3, 2), (5, 1), (7, 3)],
    [(1, 1), (2, 1), (3, 1), (4, 1), (5, 2)],
    [(2, 1), (3, 1), (3, 2), (5, 2), (7, 2)],
    [(1, 1), (2, 1), (2, 1), (3, 1), (4, 3), (5, 1)],
    [(2, 1), (3, 1), (3, 2), (4, 1), (5, 2), (5, 3)],
]

CONTROL_SYM = "(a) Z_1 with the Sym weights dropped"
CONTROL_SIGN = "(b) Z_1 with the sign(a) prefactor dropped"
CONTROL_CENTRAL = "(c) feasibility rule that ignores the central labels"
CONTROL_MINUS = "(d) m counting the -1 classes as noncentral"
CONTROL_ALL = "(e) m = n"
CONTROL_WALL = "(f) regular degree applied at signed walls with at least four noncentral entries"
CONTROLS = [CONTROL_SYM, CONTROL_SIGN, CONTROL_CENTRAL, CONTROL_MINUS, CONTROL_ALL, CONTROL_WALL]
MUTATIONS = [(CONTROL_SYM, weight4_without_sym), (CONTROL_SIGN, weight4_without_sign)]


def test_feasibility_oracles():
    """T1: hand-derived cases, then agreement of (A) and (B) on an angle grid."""
    h = F
    known = [
        ([], True), ([0], True), ([1], False), ([1, 1], True),
        ([h(1, 3)], False), ([h(1, 3), h(1, 3)], True), ([h(1, 3), h(2, 3)], False),
        ([1, h(1, 3), h(2, 3)], True), ([1, h(1, 3), h(1, 3)], False),
        ([h(1, 2)] * 3, True), ([h(1, 6), h(1, 6), h(1, 2)], False),
        ([h(2, 3)] * 3, True), ([h(5, 6)] * 3, False), ([h(5, 6)] * 3 + [1], True),
        ([h(1, 4)] * 4, True), ([h(1, 10)] * 3 + [h(1, 2)], False),
    ]
    L = 60
    for ts, want in known:
        ks = [int(t * L) for t in ts]
        shown = [str(t) for t in ts]
        check(all(F(k, L) == t for k, t in zip(ks, ts)), f"T1 known case not on the grid: {shown}")
        check(feasible_by_interval(ks, L) == want, f"T1 criterion (A) wrong on {shown}")
        check(feasible_by_odd_subsets(ks, L) == want, f"T1 criterion (B) wrong on {shown}")
    Q = 12
    tuples = [ks for size in (1, 2, 3) for ks in product(range(Q + 1), repeat=size)]
    tuples += list(combinations_with_replacement(range(Q + 1), 4))
    tuples += [ks for size in (5, 6)
               for ks in combinations_with_replacement(range(0, Q + 1, 2), size)]
    disagree = sum(feasible_by_interval(ks, Q) != feasible_by_odd_subsets(ks, Q) for ks in tuples)
    order = sum(feasible_by_interval(ks, Q) != feasible_by_interval(ks[::-1], Q) for ks in tuples)
    check(disagree == 0, f"T1 criteria (A) and (B) disagree on {disagree} of {len(tuples)} tuples")
    check(order == 0, f"T1 criterion (A) depends on the order of the classes on {order} tuples")
    print(f"T1 class products: {len(known)} hand cases pass; (A) and (B) agree on "
          f"{len(tuples) - disagree}/{len(tuples)} angle tuples (angles in units of pi/{Q})")


def test_signed_sum_spot_checks(families):
    """T2 known answers. Off walls S_mu'(0) = sign(a)(floor|a| + 1/2) = floor(a) + 1/2, so for m = 3
    B_nc(0) = 2^(n_plus) * sum over noncentral signs of prod mu' floor(a) (the 1/2 cancels):
      (2,1)(3,1)(7,1), l=1, n'=(1/2,1/2,3/2): x = (1/4,1/6,3/14), feasible, B = -3 + 1 = -2.
      (2,1)(3,2)(5,1)(7,3), l=0, n'=(0,1,1,1): x = (0,1/3,1/5,1/7), feasible, B = 2(1 - 3) = -4.
      same family, n'=(0,1,2,2): x = (0,1/3,2/5,2/7), infeasible, B = 2(1 + 2 - 3) = 0. With Sym
      dropped, S gains sign(a)/2 and sum prod mu' sign(a)/2 = (2 - 6)/2, so B = 2(-2) = -4."""
    by_pairs = {fam.pairs: fam for fam in families}
    h = F
    four = ((2, 1), (3, 2), (5, 1), (7, 3))
    cases = [
        (((2, 1), (3, 1), (7, 1)), 1, (h(1, 2), h(1, 2), h(3, 2)), weight4_true, True, -2),
        (four, 0, (0, 1, 1, 1), weight4_true, True, -4),
        (four, 0, (0, 1, 2, 2), weight4_true, False, 0),
        (four, 0, (0, 1, 2, 2), weight4_without_sym, False, -4),
    ]
    for pairs, l, nprime, weight4, want_feasible, want in cases:
        lab = Label(by_pairs[pairs], l, nprime)
        check(not lab.on_wall and lab.m == 3, f"T2 spot label {lab} must be off-wall with m = 3")
        check(lab.feasible == want_feasible, f"T2 spot label {lab}: feasible = {lab.feasible}")
        t = lab.m - 3
        direct = leading_signed_sum(lab, weight4)
        rows = signed_sums(lab.k, lab.fam.D, t, weight4)
        via_walsh = F(walsh([row[t] for row in rows])[lab.nc], 4 * lab.fam.D ** t)
        check(direct == want and via_walsh == want,
              f"T2 spot label {lab}: B = {direct} (Walsh {via_walsh}), expected {want}")
        print(f"T2 signed sum at {lab} [{weight4.__name__}]: B_nc(m-3) = {direct}, "
              f"feasible = {lab.feasible}")


def run():
    families = [Family(pairs) for pairs in FAMILY_PAIRS]
    test_feasibility_oracles()
    test_signed_sum_spot_checks(families)

    hits = {name: 0 for name in CONTROLS}
    records = []
    n_on_wall = 0
    for fam in families:
        counts = {}
        for lab in fam.labels():
            check(lab.feasible == lab.feasible_b, f"T1 criteria (A) and (B) disagree on {lab}")
            central = sum(1 << j for j, k in enumerate(lab.k) if k in (0, fam.L))
            check(lab.sin0 == central, f"T2 lambda_j = 0 must hold exactly at central classes: {lab}")
            table = z1_table(lab)
            reduced = reduce_formal(lab, table)
            kind, deg = degree_info(reduced)
            check(kind == "zero" or deg <= lab.m - 3, f"T2 formal degree {deg} > m - 3 at {lab}")
            verdict = assess(reduced, lab.feasible, lab.m)
            if lab.on_wall:
                n_on_wall += 1
                bump(counts, f"on a wall, outside the claim (claim {verdict} there)")
                if lab.m >= 4 and verdict == "violated":
                    hits[CONTROL_WALL] += 1
                continue
            shown = "Z1 = 0" if kind == "zero" else f"deg Z1 = {deg}"
            check(verdict == "holds",
                  f"T2 claim {verdict} at {lab}: m = {lab.m}, feasible = {lab.feasible}, {shown}")
            bump(counts, f"off-wall, {'feasible' if lab.feasible else 'infeasible'}, "
                         f"m = {lab.m}: {shown}")
            records.append(lab)
            for name, weight4 in MUTATIONS:
                mutated = reduce_formal(lab, z1_table(lab, weight4))
                if assess(mutated, lab.feasible, lab.m) == "violated":
                    hits[name] += 1
            noncentral = [k for k in lab.k if 0 < k < fam.L]
            if assess(reduced, feasible_by_interval(noncentral, fam.L), lab.m) == "violated":
                hits[CONTROL_CENTRAL] += 1
            if assess(reduced, lab.feasible, lab.m + lab.n_minus) == "violated":
                hits[CONTROL_MINUS] += 1
            if assess(reduced, lab.feasible, fam.n) == "violated":
                hits[CONTROL_ALL] += 1
        print(f"T2 {fam.name}: E = {fam.E}, {sum(counts.values())} labels in I_2")
        for key in sorted(counts):
            print(f"    {counts[key]:4d}  {key}")

    print("T3 coverage among off-wall labels:")
    requirements = [
        ("infeasible, m >= 3, with a central +1",
         lambda x: not x.feasible and x.m >= 3 and x.n_plus > 0),
        ("infeasible, m >= 3, with a central -1",
         lambda x: not x.feasible and x.m >= 3 and x.n_minus > 0),
        ("feasible, with a central +1", lambda x: x.feasible and x.n_plus > 0),
        ("feasible, with a central -1", lambda x: x.feasible and x.n_minus > 0),
        ("feasible, with central +1 and -1",
         lambda x: x.feasible and x.n_plus > 0 and x.n_minus > 0),
        ("m >= 3 with a noncentral class where kappa_j = 0", lambda x: x.m >= 3 and x.cos0 != 0),
    ]
    requirements += [(f"feasible, m = {m}", lambda x, m=m: x.feasible and x.m == m)
                     for m in (3, 4, 5, 6)]
    for what, pred in requirements:
        found = sum(1 for x in records if pred(x))
        print(f"    {found:4d}  {what}")
        check(found > 0, f"T3 no off-wall label: {what}")

    # The attainable interval for the first three entries ends at total angle 3/10.
    # At that boundary all four factors can commute and the linear term disappears.
    equal_orders = Family([(10, 1)] * 4)
    for last, expected_wall in ((3, True), (2, False)):
        label = Label(equal_orders, 0, (1, 1, 1, last))
        check(label.feasible and label.m == 4 and label.on_wall == expected_wall,
              "four noncentral factors at a boundary and in the adjacent chamber")
        reduced = reduce_formal(label, z1_table(label))
        verdict = assess(reduced, label.feasible, label.m)
        check(verdict == ("violated" if expected_wall else "holds"),
              "exact linear coefficient at and beside the signed wall")
        if expected_wall and verdict == "violated":
            hits[CONTROL_WALL] += 1

    print("T4 negative controls (labels with a certified violation; each must be > 0):")
    for name in CONTROLS:
        print(f"    {hits[name]:4d}  {name}")
        check(hits[name] > 0, f"T4 negative control not discriminated: {name}")

    n_feasible = sum(1 for x in records if x.feasible)
    print(f"SUMMARY: {len(records)} off-wall labels ({len(records) - n_feasible} infeasible, "
          f"{n_feasible} feasible), {n_on_wall} on-wall labels; {len(FAILURES)} failed checks")
    if FAILURES:
        print("RESULT: FAIL")
        return 1
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(run())
