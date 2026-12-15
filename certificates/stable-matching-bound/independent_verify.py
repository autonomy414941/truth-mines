"""Independent certified verifier for the stable-matching weight certificate.

Standalone: Python 3.8+ standard library only. Written from the specification
alone; it shares no code with any other verifier.

Certificate (JSON): {"N": 96, "M": 900, "h": [h_1 .. h_N], "C": C}. Every value
is read as an exact rational (decimal strings or JSON numbers; floats are never
used for certificate data).

Definitions (all exact rationals):
  h_d = C / (d (d - 1))                    for d > N
  H_d = sum_{r=1..d} (r + 1) h_r
  A_1 = 4 h_1,  A_c = H_c + h_1 + 2 h_2     for c >= 2
  lambda(x) = -ln(1 - exp(-x))

Checks (a certificate is accepted only if every check is certified):
  positive          h_d > 0 for d = 1..M (C > 0 included)
  decreasing        h_d > h_{d+1} for d = 1..M-1, including the boundary N -> N+1
  C-bound           C >= 2 + 4 / (N (N + 3))
  2h1>=ln2, h1>=2h2, 2h3>=h2, 4h1-lambda(h1)>=h2, h3<=1/10, 5h2<=8h3
  target            exp(sum_{d<=N} h_d + C/N) < 2.7826   (C/N is the exact tail sum)
  H2                lambda(2 h_d) <= H_d + h_2                     for d = 2..N+1
  H3                lambda(2 h_a) + lambda(t_a + h_c) <= H_a + A_c + delta(a, c)
                    for a = 3..M, c = 1..N+1, with
                    t_a = h_{a-1} + 2 h_a (a < M), t_M = 0,
                    delta = 0 for c > N, otherwise
                    delta = 1/2 * min_{u=2..a} [ (a + 1 - max(6, u + 1))_+ h_u
                                                 + (u - D_c)_+ E_c + (u - 1 - D_j)_+ E_j ]
                    D_i = max(6, i + 1), E_1 = h_1 / 2, E_i = h_i (i >= 2), j = max(1, c - 1).

Certified arithmetic. Every lambda inequality is checked in exponentiated form,
which is equivalent because ln is increasing and every argument is positive:
  lambda(p) <= R                  <=>  1 - e^{-p} >= e^{-R}
  lambda(p) + lambda(q) <= R      <=>  (1 - e^{-p}) (1 - e^{-q}) >= e^{-R}
  2 h_1 >= ln 2                   <=>  e^{-2 h_1} <= 1/2
  exp(S) < T                      <=>  e^{-S} > 1/T
So the only transcendental function needed is e^{-x} for x >= 0. It is enclosed
in binary fixed point (scale 2^P) with directed rounding: x is reduced to
y = x / 2^s <= 2^-8, e^{-y} is bracketed by the alternating Taylor series
(odd partial sums are lower bounds, even partial sums upper bounds, valid since
y^n/n! is nonincreasing for y <= 1), each term is rounded outward, and the
result is squared s times with outward rounding. A check passes only when the
lower bound of one side is >= the upper bound of the other; it is reported as a
certified FAIL only when the bounds prove the violation; anything else is
UNKNOWN, which also rejects.

Exit status: 0 = ACCEPT, 1 = REJECT, 2 = usage error.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
import time
from dataclasses import dataclass, field
from fractions import Fraction
from operator import add
from typing import Dict, List, Optional, Sequence, Tuple

SPEC_N = 96
SPEC_M = 900
SPEC_TARGET = Fraction("2.7826")

PASS, FAIL, UNKNOWN, SKIP = "PASS", "FAIL", "UNKNOWN", "SKIP"

# ---------------------------------------------------------------------------
# Fixed-point interval arithmetic: an integer X stands for X / 2^P.
# ---------------------------------------------------------------------------

P = 256
ONE = 1 << P


def set_precision(bits: int) -> None:
    global P, ONE
    if bits < 64:
        raise ValueError("precision must be at least 64 bits")
    P = bits
    ONE = 1 << bits


def fx_floor(q: Fraction) -> int:
    return (q.numerator << P) // q.denominator


def fx_ceil(q: Fraction) -> int:
    return -((-q.numerator << P) // q.denominator)


def mul_dn(x: int, y: int) -> int:
    """Lower bound of the product of two nonnegative fixed-point numbers."""
    return (x * y) >> P


def mul_up(x: int, y: int) -> int:
    """Upper bound of the product of two nonnegative fixed-point numbers."""
    return -((-(x * y)) >> P)


def _series_lower(y: int) -> int:
    """Lower bound of e^{-y/2^P} for 0 <= y <= 2^(P-8): an odd partial sum."""
    total = t_dn = t_up = ONE
    n = 0
    while True:
        n += 1
        den = n << P
        t_dn = (t_dn * y) // den          # <= y^n / n! (scaled)
        t_up = -((-(t_up * y)) // den)    # >= y^n / n! (scaled)
        if n & 1:
            total -= t_up
            if t_up <= 1:
                return total
        else:
            total += t_dn


def _series_upper(y: int) -> int:
    """Upper bound of e^{-y/2^P} for 0 <= y <= 2^(P-8): an even partial sum."""
    total = t_dn = t_up = ONE
    n = 0
    while True:
        n += 1
        den = n << P
        t_dn = (t_dn * y) // den
        t_up = -((-(t_up * y)) // den)
        if n & 1:
            total -= t_dn
        else:
            total += t_up
            if t_up <= 1:
                return total


def _reduction_steps(x: int) -> int:
    return max(0, x.bit_length() - (P - 8))


def expneg_lower(x: int) -> int:
    """Lower bound of e^{-x/2^P}; also a lower bound of e^{-z} for any z <= x/2^P."""
    if x < 0:
        raise ValueError("expneg_lower needs a nonnegative argument")
    s = _reduction_steps(x)
    v = _series_lower(-((-x) >> s))       # ceil(x / 2^s): larger argument, smaller value
    for _ in range(s):
        v = (v * v) >> P
    return v


def expneg_upper(x: int) -> int:
    """Upper bound of e^{-x/2^P}; also an upper bound of e^{-z} for any z >= x/2^P."""
    if x < 0:
        raise ValueError("expneg_upper needs a nonnegative argument")
    s = _reduction_steps(x)
    v = _series_upper(x >> s)             # floor(x / 2^s)
    for _ in range(s):
        v = -((-(v * v)) >> P)
    return v


def expneg_enclosure(q: Fraction) -> Tuple[int, int]:
    """(lo, hi) with lo/2^P <= e^{-q} <= hi/2^P for an exact rational q >= 0."""
    if q < 0:
        raise ValueError("expneg_enclosure needs q >= 0")
    return expneg_lower(fx_ceil(q)), expneg_upper(fx_floor(q))


def _floor_scaled(m: int, scale: Fraction) -> int:
    return (m * scale.numerator) // scale.denominator


def _ceil_scaled(m: int, scale: Fraction) -> int:
    return -((-m * scale.numerator) // scale.denominator)


def _log_ratio(num: int, den: int) -> float:
    """Float display of ln(num/den) for positive integers (not certified)."""
    if num <= 0 or den <= 0:
        return float("-inf") if num <= 0 else float("inf")
    return math.log(num) - math.log(den)


# Reference digits for the arithmetic self-test (truncated, so each true
# constant lies in [ref, ref + 10^-80]).
_E_REF = Fraction("2.71828182845904523536028747135266249775724709369995957496696762772407663035354759")
_LN2_REF = Fraction("0.69314718055994530941723212145817656807550013436025525412068000949339362196969471")
_REF_ULP = Fraction(1, 10 ** 80)


def arithmetic_self_test() -> List[str]:
    """Return a list of problems; empty when the enclosures bracket known constants."""
    problems: List[str] = []

    def check(name: str, lo: int, hi: int, ref_lo: Fraction, ref_hi: Fraction) -> None:
        lo_q, hi_q = Fraction(lo, ONE), Fraction(hi, ONE)
        if not lo <= hi:
            problems.append(name + ": inverted enclosure")
        if lo_q > ref_hi or hi_q < ref_lo:
            problems.append(name + ": enclosure misses the reference value")
        if hi_q - lo_q > Fraction(1, 1 << (P - 40)):
            problems.append(name + ": enclosure too wide")

    lo, hi = expneg_enclosure(Fraction(1))
    check("exp(-1)", lo, hi, 1 / (_E_REF + _REF_ULP), 1 / _E_REF)
    lo, hi = expneg_enclosure(Fraction(30))
    check("exp(-30)", lo, hi, (1 / (_E_REF + _REF_ULP)) ** 30, (1 / _E_REF) ** 30)
    # e^{-ln2_ref} = (1/2) e^{ln2 - ln2_ref} lies in [1/2, (1/2) e^{10^-80}].
    lo, hi = expneg_enclosure(_LN2_REF)
    check("exp(-ln2)", lo, hi, Fraction(1, 2), Fraction(1, 2) * (1 + 2 * _REF_ULP))
    lo, hi = expneg_enclosure(Fraction(0))
    if (lo, hi) != (ONE, ONE):
        problems.append("exp(-0) is not exactly 1")
    # Loose float cross-check across the argument range used here.
    for x in (Fraction(1, 10 ** 7), Fraction(3, 1000), Fraction(1, 3), Fraction(7, 2), Fraction(123, 4)):
        lo, hi = expneg_enclosure(x)
        ref = math.exp(-float(x))
        if not (lo / ONE <= ref * (1 + 1e-12) and hi / ONE >= ref * (1 - 1e-12)):
            problems.append("exp(-%s) disagrees with the float reference" % x)
    return problems


# ---------------------------------------------------------------------------
# Certificate input
# ---------------------------------------------------------------------------


class CertificateError(ValueError):
    pass


_DECIMAL = re.compile(r"[+-]?(\d+(\.\d*)?|\.\d+)([eE][+-]?\d+)?")


def _reject_constant(name: str) -> None:
    raise CertificateError("non-finite JSON constant %s" % name)


def _exact(value: object, what: str) -> Fraction:
    if isinstance(value, bool):
        raise CertificateError("%s: booleans are not numbers" % what)
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str) and _DECIMAL.fullmatch(value):
        return Fraction(value)
    raise CertificateError("%s: expected an exact decimal, got %r" % (what, value))


@dataclass(frozen=True)
class Certificate:
    N: int
    M: int
    h: Tuple[Fraction, ...]  # h_1 .. h_N
    C: Fraction


def parse_certificate_text(text: str) -> object:
    return json.loads(text, parse_float=Fraction, parse_constant=_reject_constant)


def certificate_from_obj(obj: object) -> Certificate:
    if not isinstance(obj, dict):
        raise CertificateError("certificate must be a JSON object")
    keys = set(obj)
    if keys != {"N", "M", "h", "C"}:
        raise CertificateError("certificate keys must be exactly N, M, h, C; got %s" % sorted(keys))
    n, m = obj["N"], obj["M"]
    for name, value in (("N", n), ("M", m)):
        if isinstance(value, bool) or not isinstance(value, int):
            raise CertificateError("%s must be an integer" % name)
    if n != SPEC_N or m != SPEC_M:
        raise CertificateError("specification requires N=%d, M=%d; got N=%d, M=%d" % (SPEC_N, SPEC_M, n, m))
    hs = obj["h"]
    if not isinstance(hs, list) or len(hs) != n:
        raise CertificateError("h must be a list of exactly N=%d values" % n)
    h = tuple(_exact(v, "h[%d]" % (i + 1)) for i, v in enumerate(hs))
    return Certificate(N=n, M=m, h=h, C=_exact(obj["C"], "C"))


# ---------------------------------------------------------------------------
# H3 rules. Only "modified" is the specification; the others exist so the
# negative controls can show the verifier distinguishes them.
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class H3Rule:
    name: str
    scale: Fraction   # factor applied to the minimum over u (0 means delta = 0)
    c_term: bool      # include (u - D_c)_+ E_c
    j_term: bool      # include (u - 1 - D_j)_+ E_j
    description: str


H3_RULES: Dict[str, H3Rule] = {r.name: r for r in (
    H3Rule("modified", Fraction(1, 2), True, True,
           "specification: delta = 1/2 min_u [g + E_c term + E_j term]"),
    H3Rule("no-delta", Fraction(0), False, False, "delta = 0"),
    H3Rule("half-c-only", Fraction(1, 2), True, False, "delta = 1/2 min_u [g + E_c term]"),
    H3Rule("half-j-only", Fraction(1, 2), False, True, "delta = 1/2 min_u [g + E_j term]"),
    H3Rule("full-credit", Fraction(1), True, True, "delta = min_u [g + E_c term + E_j term] (not halved)"),
    H3Rule("full-c-only", Fraction(1), True, False, "delta = min_u [g + E_c term] (not halved)"),
    H3Rule("full-j-only", Fraction(1), False, True, "delta = min_u [g + E_j term] (not halved)"),
)}
SPEC_RULE = "modified"


# ---------------------------------------------------------------------------
# Verification
# ---------------------------------------------------------------------------


@dataclass
class CheckResult:
    name: str
    status: str
    detail: str = ""
    worst_slack: Optional[float] = None    # float display of a certified slack bound
    witness: Optional[str] = None
    counts: Dict[str, int] = field(default_factory=dict)


@dataclass
class Prepared:
    N: int
    M: int
    C: Fraction
    h: List[Fraction]     # index 0 unused; 1..M
    H: List[Fraction]     # H[0] = 0; 1..M
    h_lo: List[int]
    h_hi: List[int]


def prepare(cert: Certificate) -> Prepared:
    n, m = cert.N, cert.M
    h: List[Fraction] = [Fraction(0)] + list(cert.h)
    for d in range(n + 1, m + 1):
        h.append(cert.C / (d * (d - 1)))
    big_h = [Fraction(0)] * (m + 1)
    for d in range(1, m + 1):
        big_h[d] = big_h[d - 1] + (d + 1) * h[d]
    return Prepared(n, m, cert.C, h, big_h,
                    [fx_floor(x) for x in h], [fx_ceil(x) for x in h])


def _judge(prod_lo: int, prod_hi: int, er_lo: int, er_hi: int) -> str:
    """Compare (1-e^{-p})... against e^{-R}: PASS if product >= e^{-R} is proved."""
    if prod_lo >= er_hi:
        return PASS
    if prod_hi < er_lo:
        return FAIL
    return UNKNOWN


def _lambda_le(args: Sequence[Fraction], rhs: Fraction) -> Tuple[str, float]:
    """Certify sum_i lambda(args_i) <= rhs for exact rationals args_i > 0."""
    prod_lo, prod_hi = ONE, ONE
    for x in args:
        e_lo, e_hi = expneg_enclosure(x)
        prod_lo = mul_dn(prod_lo, max(0, ONE - e_hi))
        prod_hi = mul_up(prod_hi, ONE - e_lo)
    if rhs < 0:
        return FAIL, float(rhs)  # the lambda sum is positive
    er_lo, er_hi = expneg_enclosure(rhs)
    status = _judge(prod_lo, prod_hi, er_lo, er_hi)
    slack = _log_ratio(prod_lo, er_hi) if status == PASS else _log_ratio(prod_hi, er_lo)
    return status, slack


def _exact_check(name: str, ok: bool, detail: str) -> CheckResult:
    return CheckResult(name, PASS if ok else FAIL, detail)


def _scalar_checks(prep: Prepared) -> List[CheckResult]:
    h, n, c = prep.h, prep.N, prep.C
    out: List[CheckResult] = []
    c_min = 2 + Fraction(4, n * (n + 3))
    out.append(_exact_check("C-bound", c >= c_min, "C - (2 + 4/(N(N+3))) = %.6e" % float(c - c_min)))

    e_lo, e_hi = expneg_enclosure(2 * h[1])
    half = ONE >> 1
    status = PASS if e_hi <= half else (FAIL if e_lo > half else UNKNOWN)
    margin = _log_ratio(half, e_hi) if status == PASS else _log_ratio(half, e_lo)
    out.append(CheckResult("2h1>=ln2", status, "certified 2h1 - ln2 bound ~ %.6e" % margin, margin))

    out.append(_exact_check("h1>=2h2", h[1] >= 2 * h[2], "h1 - 2h2 = %.6e" % float(h[1] - 2 * h[2])))
    out.append(_exact_check("2h3>=h2", 2 * h[3] >= h[2], "2h3 - h2 = %.6e" % float(2 * h[3] - h[2])))

    status, slack = _lambda_le([h[1]], 4 * h[1] - h[2])
    out.append(CheckResult("4h1-lambda(h1)>=h2", status,
                           "certified slack bound ~ %.6e" % slack, slack))

    out.append(_exact_check("h3<=1/10", h[3] <= Fraction(1, 10), "1/10 - h3 = %.6e" % float(Fraction(1, 10) - h[3])))
    out.append(_exact_check("5h2<=8h3", 5 * h[2] <= 8 * h[3], "8h3 - 5h2 = %.6e" % float(8 * h[3] - 5 * h[2])))
    return out


def _format_decimal(q: Fraction, digits: int, up: bool) -> str:
    scaled = q * 10 ** digits
    k = -((-scaled.numerator) // scaled.denominator) if up else scaled.numerator // scaled.denominator
    sign = "-" if k < 0 else ""
    k = abs(k)
    return f"{sign}{k // 10 ** digits}.{k % 10 ** digits:0{digits}d}"


def _target_check(prep: Prepared, target: Fraction) -> CheckResult:
    s = sum(prep.h[1:prep.N + 1], Fraction(0)) + prep.C / prep.N
    e_lo, e_hi = expneg_enclosure(s)
    # exp(S) < T  <=>  e^{-S} > 1/T  <=>  e^{-S} T > 1
    if e_lo * target.numerator > ONE * target.denominator:
        status = PASS
    elif e_hi * target.numerator <= ONE * target.denominator:
        status = FAIL
    else:
        status = UNKNOWN
    exp_lo, exp_hi = Fraction(ONE, e_hi), Fraction(ONE, e_lo)
    detail = "exp(S) in [%s, %s], target %s" % (
        _format_decimal(exp_lo, 12, False), _format_decimal(exp_hi, 12, True), target)
    margin = _log_ratio(target.numerator * e_lo, target.denominator * ONE)
    return CheckResult("target", status, detail, margin)


class _Tracker:
    """Collects per-instance outcomes of a family check (H2 or H3)."""

    def __init__(self, name: str):
        self.name = name
        self.counts = {PASS: 0, FAIL: 0, UNKNOWN: 0}
        self.worst: Optional[Tuple[float, str]] = None
        self.examples: List[str] = []

    def add(self, status: str, slack: float, where: str) -> None:
        self.counts[status] += 1
        if self.worst is None or slack < self.worst[0]:
            self.worst = (slack, where)
        if status != PASS and len(self.examples) < 5:
            self.examples.append("%s %s (slack ~ %.3e)" % (where, status, slack))

    def result(self, total: int, stopped_early: bool) -> CheckResult:
        if self.counts[FAIL]:
            status = FAIL
        elif self.counts[UNKNOWN]:
            status = UNKNOWN
        else:
            status = PASS
        checked = sum(self.counts.values())
        detail = "%d/%d instances certified" % (self.counts[PASS], total)
        if stopped_early:
            detail += " (stopped at first non-pass)"
        if self.examples:
            detail += "; " + "; ".join(self.examples)
        res = CheckResult(self.name, status, detail, counts=dict(self.counts, checked=checked, total=total))
        if self.worst is not None:
            res.worst_slack, res.witness = self.worst
        return res


def _h2_check(prep: Prepared, fail_fast: bool) -> CheckResult:
    h, big_h, n = prep.h, prep.H, prep.N
    tr = _Tracker("H2")
    total = n
    for d in range(2, n + 2):
        status, slack = _lambda_le([2 * h[d]], big_h[d] + h[2])
        tr.add(status, slack, "d=%d" % d)
        if fail_fast and status != PASS:
            return tr.result(total, True)
    return tr.result(total, False)


def _h3_check(prep: Prepared, rule: H3Rule, fail_fast: bool, progress: bool) -> CheckResult:
    n, m, h, big_h = prep.N, prep.M, prep.h, prep.H
    h_lo, h_hi = prep.h_lo, prep.h_hi
    tr = _Tracker("H3[%s]" % rule.name)
    total = (m - 2) * (n + 1)
    started = time.time()

    cols = range(1, n + 2)
    e_hc = [(0, 0)] + [expneg_enclosure(h[c]) for c in cols]
    a_c = [Fraction(0), 4 * h[1]] + [big_h[c] + h[1] + 2 * h[2] for c in range(2, n + 2)]
    e_ac = [(0, 0)] + [expneg_enclosure(a_c[c]) for c in cols]

    use_delta = rule.scale != 0
    us = range(2, m + 1)

    def e_bounds(i: int) -> Tuple[int, int]:
        if i == 1:
            half_h1 = h[1] / 2
            return fx_floor(half_h1), fx_ceil(half_h1)
        return h_lo[i], h_hi[i]

    def k_list(c: int, upper: bool) -> List[int]:
        d_c, j = max(6, c + 1), max(1, c - 1)
        d_j = max(6, j + 1)
        e_c = e_bounds(c)[1 if upper else 0]
        e_j = e_bounds(j)[1 if upper else 0]
        return [(max(0, u - d_c) * e_c if rule.c_term else 0)
                + (max(0, u - 1 - d_j) * e_j if rule.j_term else 0) for u in us]

    k_lo = [None] + [k_list(c, False) for c in range(1, n + 1)] if use_delta else None
    k_hi: Dict[int, List[int]] = {}

    for a in range(3, m + 1):
        e2h_lo, e2h_hi = expneg_enclosure(2 * h[a])
        t = h[a - 1] + 2 * h[a] if a < m else Fraction(0)
        et_lo, et_hi = expneg_enclosure(t)
        eh_lo, eh_hi = expneg_enclosure(big_h[a])
        p_lo, p_hi = max(0, ONE - e2h_hi), ONE - e2h_lo
        coef = [max(0, a + 1 - max(6, u + 1)) for u in range(2, a + 1)]
        g_lo = [k * h_lo[u] for k, u in zip(coef, range(2, a + 1))] if use_delta else None
        g_hi: Optional[List[int]] = None
        for c in cols:
            q_lo = max(0, ONE - mul_up(et_hi, e_hc[c][1]))
            prod_lo = mul_dn(p_lo, q_lo)
            if use_delta and c <= n:
                delta_lo = _floor_scaled(min(map(add, g_lo, k_lo[c])), rule.scale)
            else:
                delta_lo = 0
            er_hi = mul_up(mul_up(eh_hi, e_ac[c][1]), expneg_upper(delta_lo))
            where = "a=%d,c=%d" % (a, c)
            if prod_lo >= er_hi:
                tr.add(PASS, _log_ratio(prod_lo, er_hi), where)
                continue
            # Not certified: decide whether the violation itself is certified.
            q_hi = ONE - mul_dn(et_lo, e_hc[c][0])
            prod_hi = mul_up(p_hi, q_hi)
            if use_delta and c <= n:
                if g_hi is None:
                    g_hi = [k * h_hi[u] for k, u in zip(coef, range(2, a + 1))]
                if c not in k_hi:
                    k_hi[c] = k_list(c, True)
                delta_hi = _ceil_scaled(min(map(add, g_hi, k_hi[c])), rule.scale)
            else:
                delta_hi = 0
            er_lo = mul_dn(mul_dn(eh_lo, e_ac[c][0]), expneg_lower(delta_hi))
            status = FAIL if prod_hi < er_lo else UNKNOWN
            tr.add(status, _log_ratio(prod_hi, er_lo), where)
            if fail_fast:
                return tr.result(total, True)
        if progress and (a % 100 == 0 or a == m):
            print("  H3[%s] a=%d/%d  %.1fs" % (rule.name, a, m, time.time() - started), file=sys.stderr)
    return tr.result(total, False)


@dataclass
class Report:
    results: List[CheckResult]
    rule: str
    target: Fraction
    precision_bits: int
    seconds: float

    @property
    def accepted(self) -> bool:
        return bool(self.results) and all(r.status == PASS for r in self.results)

    @property
    def spec_configuration(self) -> bool:
        return self.rule == SPEC_RULE and self.target == SPEC_TARGET

    def first_failure(self) -> Optional[CheckResult]:
        for r in self.results:
            if r.status != PASS:
                return r
        return None

    def to_json(self) -> dict:
        return {
            "verdict": "ACCEPT" if self.accepted else "REJECT",
            "spec_configuration": self.spec_configuration,
            "h3_rule": self.rule,
            "target": str(self.target),
            "precision_bits": self.precision_bits,
            "seconds": round(self.seconds, 3),
            "checks": [{"name": r.name, "status": r.status, "detail": r.detail,
                        "worst_slack": r.worst_slack, "witness": r.witness, "counts": r.counts}
                       for r in self.results],
        }


def verify_obj(obj: object, rule: str = SPEC_RULE, target: Fraction = SPEC_TARGET,
               fail_fast: bool = False, progress: bool = False) -> Report:
    started = time.time()
    h3_rule = H3_RULES[rule]
    results: List[CheckResult] = []

    def done() -> Report:
        return Report(results, rule, target, P, time.time() - started)

    def stop() -> bool:
        return fail_fast and results[-1].status != PASS

    problems = arithmetic_self_test()
    results.append(CheckResult("arithmetic-self-test", FAIL if problems else PASS, "; ".join(problems)))
    if problems:
        return done()

    try:
        cert = certificate_from_obj(obj)
    except CertificateError as exc:
        results.append(CheckResult("input", FAIL, str(exc)))
        return done()
    results.append(CheckResult("input", PASS, "N=%d M=%d, exact decimals" % (cert.N, cert.M)))

    prep = prepare(cert)
    h, m = prep.h, prep.M
    bad = [d for d in range(1, m + 1) if h[d] <= 0]
    results.append(_exact_check("positive", not bad, "h_d > 0 for d=1..%d" % m if not bad else
                                "non-positive at d=%s" % bad[:5]))
    if bad:
        # lambda is undefined at nonpositive arguments; the remaining checks are meaningless.
        results.append(CheckResult("remaining-checks", SKIP, "skipped because some h_d <= 0"))
        return done()
    if stop():
        return done()
    bad = [d for d in range(1, m) if not h[d] > h[d + 1]]
    results.append(_exact_check("decreasing", not bad,
                                "h_d > h_{d+1} for d=1..%d incl. boundary %d->%d" % (m - 1, prep.N, prep.N + 1)
                                if not bad else "not strictly decreasing at d=%s" % bad[:5]))
    if stop():
        return done()
    for r in _scalar_checks(prep):
        results.append(r)
        if stop():
            return done()
    results.append(_target_check(prep, target))
    if stop():
        return done()
    results.append(_h2_check(prep, fail_fast))
    if stop():
        return done()
    results.append(_h3_check(prep, h3_rule, fail_fast, progress))
    return done()


def verify_file(path: str, **kwargs) -> Report:
    try:
        with open(path, "r", encoding="utf-8") as fh:
            obj = parse_certificate_text(fh.read())
    except (OSError, ValueError) as exc:
        report = Report([CheckResult("input", FAIL, "cannot read certificate: %s" % exc)],
                        kwargs.get("rule", SPEC_RULE), kwargs.get("target", SPEC_TARGET), P, 0.0)
        return report
    return verify_obj(obj, **kwargs)


def print_report(report: Report, out=sys.stdout) -> None:
    for r in report.results:
        line = "%-22s %-7s %s" % (r.name, r.status, r.detail)
        if r.worst_slack is not None and r.witness:
            line += "  [worst slack ~ %.3e at %s]" % (r.worst_slack, r.witness)
        print(line, file=out)
    config = "h3-rule=%s target=%s precision=%d bits" % (report.rule, report.target, report.precision_bits)
    if not report.spec_configuration:
        config += " (NOT the specification configuration)"
    print("VERDICT: %s  (%s, %.1fs)" % ("ACCEPT" if report.accepted else "REJECT", config, report.seconds),
          file=out)


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Independent certified verifier for the weight certificate.")
    ap.add_argument("certificate", nargs="?", default="weights.json", help="certificate JSON (default: weights.json)")
    ap.add_argument("--target", default=str(SPEC_TARGET), help="target bound for exp(S) (default: %(default)s)")
    ap.add_argument("--h3-rule", default=SPEC_RULE, choices=sorted(H3_RULES),
                    help="H3 delta rule; only 'modified' is the specification")
    ap.add_argument("--bits", type=int, default=P, help="fixed-point precision in bits (default: %(default)s)")
    ap.add_argument("--fail-fast", action="store_true", help="stop at the first check that is not certified")
    ap.add_argument("--report", help="also write a JSON report to this file")
    ap.add_argument("--quiet", action="store_true", help="no progress output")
    args = ap.parse_args(argv)
    try:
        target = Fraction(args.target)
    except (ValueError, ZeroDivisionError):
        ap.error("--target must be a rational number")
    if target <= 0:
        ap.error("--target must be positive")
    set_precision(args.bits)
    report = verify_file(args.certificate, rule=args.h3_rule, target=target,
                         fail_fast=args.fail_fast, progress=not args.quiet)
    print_report(report)
    if args.report:
        with open(args.report, "w", encoding="utf-8") as fh:
            json.dump(report.to_json(), fh, indent=1)
            fh.write("\n")
    return 0 if report.accepted else 1


if __name__ == "__main__":
    sys.exit(main())
