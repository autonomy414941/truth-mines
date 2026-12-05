#!/usr/bin/env python3
"""Independent exact checker for two claims about truncated Jacobi sums.

Write T_k = k(k+1)/2.

(A) p_n(z) = sum_{k=0}^{n} (-1)^k (2k+1) z^{k(k+1)}.  For even n, p_n has no
    real zeros.  For odd n, p_n has exactly two real zeros, both simple, both
    in the open interval (-1, 1).

(B) t(m) = number of 3-coloured partitions of m (t(m) = 0 for m < 0).  For all
    n >= 1, m >= 1:  (-1)^n sum_{j=0}^{n} (-1)^j (2j+1) t(m - T_j) >= 0, with
    strict inequality when m >= T_{n+1}.

Reduction for (A).  Only even powers of z occur, so p_n(z) = P_n(z^2) with
P_n(q) = sum_k (-1)^k (2k+1) q^{T_k}.  A real z gives q = z^2 >= 0, and
P_n(0) = 1, so the real zeros of p_n are exactly +-sqrt(q0) for the positive
zeros q0 of P_n.  Since p_n'(z) = 2 z P_n'(z^2) and z0 != 0, z0 is simple iff
q0 is simple, and |z0| < 1 iff q0 < 1.  So (A) for a given n says: P_n(1) != 0,
P_n has no zero in (1, inf), and its zeros in (0, 1), counted with
multiplicity, number 1 for odd n and 0 for even n.

Root counting for (A), two independent exact methods:
  * Descartes' rule of signs with dyadic bisection (Vincent-Collins-Akritas).
    The sign variations of (1+x)^d Q(1/(1+x)) bound the zeros of Q in (0, 1)
    counted with multiplicity and have the same parity, so a value of 0 or 1
    is exact, and 1 means one simple zero.  Zeros in (1, inf) are zeros in
    (0, 1) of the reversed polynomial.  Bisection midpoints that are zeros are
    found exactly and their multiplicity is counted.
  * Sturm sequences over Z (pseudo-remainders with positive multipliers and
    positive content removal, which keep every sign Sturm's theorem uses).
    Multiple zeros are the zeros of gcd(P, P'), the last member; a second
    Sturm count shows it has no positive zero.  Run on P_n(q), and on p_n(z)
    itself without the reduction.

Method for (B).  t is computed from m t(m) = 3 sum_{k=1}^{m} sigma(k) t(m-k)
(logarithmic derivative of prod (1-q^j)^-3), and cross-checked against the
direct product expansion and against Jacobi's identity
sum_j (-1)^j (2j+1) t(m - T_j) = [m == 0].

Negative controls run in-process; each must fail with a specific label, and
the program raises if one passes.  Standard library only; exact arithmetic.
"""

import sys
import time
from fractions import Fraction
from itertools import accumulate
from math import gcd

N_A = 40          # claim (A) by Descartes bisection, 1 <= n <= N_A
N_S = 18          # claim (A) by Sturm sequences of P_n(q), 1 <= n <= N_S
N_Z = 14          # claim (A) by Sturm sequences of p_n(z), 1 <= n <= N_Z
N_B = 20          # claim (B) for 1 <= n <= N_B
M_B = 400         # claim (B) for 1 <= m <= M_B
MAX_DEPTH = 64    # bisection depth after which isolation is reported failed


class CheckFailure(ArithmeticError):
    def __init__(self, label, detail):
        super().__init__("[%s] %s" % (label, detail))
        self.label = label


CHECKS = {"count": 0}


def check(cond, label, detail):
    if not cond:
        raise CheckFailure(label, detail)
    CHECKS["count"] += 1


def tri(k):
    return k * (k + 1) // 2


# ---------------------------------------------------------------------------
# Integer polynomials: lists of ints, highest degree first, no leading zeros.

def trim(p):
    i = 0
    while i < len(p) and p[i] == 0:
        i += 1
    return p[i:]


def from_terms(terms):
    """terms: dict degree -> coefficient."""
    d = max(terms)
    out = [0] * (d + 1)
    for e, c in terms.items():
        out[d - e] += c
    return trim(out)


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def derivative(p):
    d = len(p) - 1
    return trim([c * (d - i) for i, c in enumerate(p[:-1])])


def content(p):
    g = 0
    for c in p:
        g = gcd(g, c)
        if g == 1:
            break
    return g


def primitive(p):
    g = content(p)
    return [c // g for c in p] if g > 1 else p


def sign(x):
    return (x > 0) - (x < 0)


def sign_at(p, point):
    """Exact sign of p at a Fraction, or at +-infinity given as +1 / -1."""
    if isinstance(point, str):
        s = sign(p[0])
        if point == "-inf" and (len(p) - 1) % 2 == 1:
            s = -s
        return s
    num, den = point.numerator, point.denominator
    # den^deg * p(num/den) by homogeneous Horner; den > 0 keeps the sign.
    v = p[0]
    dpow = 1
    for c in p[1:]:
        dpow *= den
        v = v * num + c * dpow
    return sign(v)


ZERO, ONE, MINUS_ONE = Fraction(0), Fraction(1), Fraction(-1)
PLUS_INF, MINUS_INF = "+inf", "-inf"


# ---------------------------------------------------------------------------
# Root counting by Descartes' rule of signs with bisection.

def taylor_shift_one(p):
    """Coefficients of p(x + 1)."""
    a = list(p)
    d = len(a) - 1
    for i in range(d):
        a[:d - i + 1] = accumulate(a[:d - i + 1])
    return a


def sign_variations(p):
    s = [c for c in p if c]
    return sum(1 for x, y in zip(s, s[1:]) if (x > 0) != (y > 0))


def descartes_unit(Q):
    """Upper bound, of the right parity, for the zeros of Q in (0, 1) counted
    with multiplicity.  Needs Q(0) != 0, so that reversal keeps the degree."""
    return sign_variations(taylor_shift_one(Q[::-1]))


def isolate_unit(Q):
    """Zeros of Q in (0, 1) as a list of (lo, hi, multiplicity).

    lo < hi: exactly one zero in (lo, hi), and it is simple.
    lo == hi: a zero at lo with the given multiplicity.
    """
    if Q[-1] == 0:
        raise CheckFailure("internal", "isolate_unit needs Q(0) != 0")
    found = []
    stack = [(primitive(Q), 0, 0)]       # (poly, depth, index)
    while stack:
        q, depth, idx = stack.pop()
        lo, hi = Fraction(idx, 2 ** depth), Fraction(idx + 1, 2 ** depth)
        v = descartes_unit(q)
        if v == 0:
            continue
        if v == 1:
            found.append((lo, hi, 1))
            continue
        if depth >= MAX_DEPTH:
            raise CheckFailure("isolation-depth",
                               "no isolation of zeros near %s" % lo)
        left = primitive([c << i for i, c in enumerate(q)])   # 2^d q(x/2)
        right = taylor_shift_one(left)                         # left(x + 1)
        mult = 0
        while right[-1] == 0:            # the midpoint is a zero
            right.pop()
            mult += 1
        if mult:
            found.append(((lo + hi) / 2, (lo + hi) / 2, mult))
        stack.append((left, depth + 1, 2 * idx))
        stack.append((primitive(right), depth + 1, 2 * idx + 1))
    return sorted(found)


def summarize(zeros):
    return {"distinct": len(zeros),
            "multiple": sum(1 for _, _, m in zeros if m > 1)}


def profile_q_descartes(P):
    """Zeros of P on q > 0.  Needs P(0) != 0 and P(1) != 0."""
    check(sign_at(P, ZERO) != 0, "q-endpoint", "P(0) = 0")
    check(sign_at(P, ONE) != 0, "q-endpoint", "P(1) = 0")
    inside = isolate_unit(P)
    above = isolate_unit(P[::-1])        # q = 1/u, u in (0, 1)
    a, b = summarize(inside), summarize(above)
    return {"in_0_1": a["distinct"], "above_1": b["distinct"],
            "multiple_positive": a["multiple"] + b["multiple"],
            "zeros_0_1": inside}


# ---------------------------------------------------------------------------
# Root counting by Sturm sequences.

def pseudo_remainder(a, b):
    """r = c*a - Q*b with c a positive integer and deg r < deg b.

    Requires b[0] > 0.  Then r is a positive multiple of the remainder of a
    by b over Q, so it has that remainder's sign at every point.
    """
    lb = b[0]
    m = len(b)
    tail = b[1:]
    r = list(a)
    n = len(r)
    if n < m:
        return r
    for s in range(n - m + 1):
        h = r[s]
        if h == 0:
            continue
        r[s] = 0
        if lb == 1:
            r[s + 1:s + m] = [x - h * y for x, y in zip(r[s + 1:s + m], tail)]
        else:
            r[s + 1:s + m] = [x * lb - h * y
                              for x, y in zip(r[s + 1:s + m], tail)]
            r[s + m:] = [x * lb for x in r[s + m:]]
    return trim(r[n - m + 1:])


def sturm_sequence(p):
    """p, p', -rem, ... up to positive factors; last member ~ gcd(p, p')."""
    seq = [p, derivative(p)]
    while len(seq[-1]) > 1:
        a, b = seq[-2], seq[-1]
        b_pos = b if b[0] > 0 else [-c for c in b]
        r = pseudo_remainder(a, b_pos)
        if not r:
            break
        g = content(r)
        seq.append([-(c // g) for c in r])
    return seq


def variations(seq, point):
    signs = [s for s in (sign_at(p, point) for p in seq) if s != 0]
    return sum(1 for x, y in zip(signs, signs[1:]) if x != y)


def distinct_roots(seq, a, b):
    """Distinct real zeros of seq[0] in (a, b]; requires seq[0](a) != 0."""
    if sign_at(seq[0], a) == 0:
        raise CheckFailure("internal", "Sturm count from a zero %s" % (a,))
    return variations(seq, a) - variations(seq, b)


def profile_q_sturm(P):
    """Zeros of P on q > 0.  Needs P(0) != 0 and P(1) != 0."""
    check(sign_at(P, ZERO) != 0, "q-endpoint", "P(0) = 0")
    check(sign_at(P, ONE) != 0, "q-endpoint", "P(1) = 0")
    seq = sturm_sequence(P)
    g = seq[-1]
    multiple = 0
    if len(g) > 1:
        multiple = distinct_roots(sturm_sequence(g), ZERO, PLUS_INF)
    return {"in_0_1": distinct_roots(seq, ZERO, ONE),
            "above_1": distinct_roots(seq, ONE, PLUS_INF),
            "multiple_positive": multiple, "seq": seq}


def profile_z_sturm(p):
    """Zeros of p on the real line.  Needs p(-1) != 0 and p(1) != 0."""
    check(sign_at(p, MINUS_ONE) != 0, "z-endpoint", "p(-1) = 0")
    check(sign_at(p, ONE) != 0, "z-endpoint", "p(1) = 0")
    seq = sturm_sequence(p)
    g = seq[-1]
    multiple = 0
    if len(g) > 1:
        multiple = distinct_roots(sturm_sequence(g), MINUS_INF, PLUS_INF)
    inside = distinct_roots(seq, MINUS_ONE, ONE)
    total = distinct_roots(seq, MINUS_INF, PLUS_INF)
    return {"inside": inside, "outside": total - inside,
            "multiple_real": multiple}


# ---------------------------------------------------------------------------
# Claim (A)

def P_of_q(n, signed=True):
    """P_n(q), where p_n(z) = P_n(z^2)."""
    return from_terms({tri(k): ((-1) ** k if signed else 1) * (2 * k + 1)
                       for k in range(n + 1)})


def p_of_z(n, signed=True):
    return from_terms({k * (k + 1): ((-1) ** k if signed else 1) * (2 * k + 1)
                       for k in range(n + 1)})


def require_shape_q(prof, expected_in_0_1, name):
    """Real zeros of P(z^2): 2*expected, all simple, all in (-1, 1)."""
    check(prof["in_0_1"] == expected_in_0_1, "count-inside",
          "%s: %d zeros in (0,1), expected %d"
          % (name, prof["in_0_1"], expected_in_0_1))
    check(prof["above_1"] == 0, "count-outside",
          "%s: %d zeros in (1, inf)" % (name, prof["above_1"]))
    check(prof["multiple_positive"] == 0, "simple",
          "%s: %d multiple positive zeros"
          % (name, prof["multiple_positive"]))


def require_shape_z(prof, expected_inside, name):
    check(prof["inside"] == expected_inside, "count-inside",
          "%s: %d real zeros in (-1,1), expected %d"
          % (name, prof["inside"], expected_inside))
    check(prof["outside"] == 0, "count-outside",
          "%s: %d real zeros outside (-1,1)" % (name, prof["outside"]))
    check(prof["multiple_real"] == 0, "simple",
          "%s: %d multiple real zeros" % (name, prof["multiple_real"]))


def claim_A_descartes(n, signed=True):
    P = P_of_q(n, signed)
    check(P[-1] == 1, "q-constant", "n=%d: P_n(0) != 1" % n)
    prof = profile_q_descartes(P)
    require_shape_q(prof, n % 2, "P_%d" % n)
    if n % 2 == 1:
        # Intermediate value theorem agrees: P(0) > 0 > P(1).
        check(sign_at(P, ZERO) > 0 > sign_at(P, ONE), "ivt",
              "n=%d: no sign change of P_n on [0,1]" % n)
    return prof["zeros_0_1"]


def claim_A_sturm(n, zeros_0_1=None, signed=True):
    P = P_of_q(n, signed)
    prof = profile_q_sturm(P)
    require_shape_q(prof, n % 2, "P_%d" % n)
    for lo, hi, _ in zeros_0_1 or []:
        # The Sturm count inside the Descartes isolating interval is 1.
        check(distinct_roots(prof["seq"], lo, hi) == 1, "cross-method",
              "n=%d: Sturm count in (%s, %s) is not 1" % (n, lo, hi))


def claim_A_z(n, signed=True):
    require_shape_z(profile_z_sturm(p_of_z(n, signed)), 2 * (n % 2),
                    "p_%d" % n)


KEYS = ("in_0_1", "above_1", "multiple_positive")


def known_q_polynomials():
    lin = lambda a, b: [a, -b]            # a*q - b, zero at b/a
    sq1 = [1, 0, 1]                       # q^2 + 1, no real zeros
    prod = [1]
    for k in range(2, 10):
        prod = mul(prod, lin(k, 1))        # zeros 1/2, ..., 1/9
    return {
        "(3q-1)(2q-1)(q^2+1)": (mul(mul(lin(3, 1), lin(2, 1)), sq1),
                                (2, 0, 0)),
        "(4q-1)^2(q^2+q+1)": (mul(mul(lin(4, 1), lin(4, 1)), [1, 1, 1]),
                              (1, 0, 1)),
        "(3q-1)(2q-3)(q^2+1)": (mul(mul(lin(3, 1), lin(2, 3)), sq1),
                                (1, 1, 0)),
        "(5q-1)(q-2)(q-3)(q+4)": (mul(mul(mul(lin(5, 1), lin(1, 2)),
                                          lin(1, 3)), [1, 4]), (1, 2, 0)),
        "prod_{k=2..9}(kq-1)": (prod, (8, 0, 0)),
        "(7q-5)(q^2+1)": (mul(lin(7, 5), sq1), (1, 0, 0)),
    }


def known_z_polynomials():
    return {
        "(4z^2-1)(z^2+1)": (mul([4, 0, -1], [1, 0, 1]), (2, 0, 0)),
        "(4z^2-1)^2(z^2+1)": (mul(mul([4, 0, -1], [4, 0, -1]), [1, 0, 1]),
                              (2, 0, 2)),
        "(z^2-4)(9z^2-1)": (mul([1, 0, -4], [9, 0, -1]), (2, 2, 0)),
    }


def run_root_counter_controls():
    """Polynomials with known real zeros: both counters must be exact."""
    for name, (poly, want) in known_q_polynomials().items():
        for method, profile in (("Descartes", profile_q_descartes),
                                ("Sturm", profile_q_sturm)):
            prof = profile(poly)
            got = tuple(prof[k] for k in KEYS)
            check(got == want, "root-counter",
                  "%s by %s: got %r, expected %r" % (name, method, got, want))
    for name, (poly, want) in known_z_polynomials().items():
        prof = profile_z_sturm(poly)
        got = (prof["inside"], prof["outside"], prof["multiple_real"])
        check(got == want, "root-counter",
              "%s: got %r, expected %r" % (name, got, want))


def expect_failure(label, fn, name):
    """fn must raise CheckFailure with this label; counts as one check."""
    saved = CHECKS["count"]
    try:
        fn()
    except CheckFailure as exc:
        CHECKS["count"] = saved
        if exc.label != label:
            raise CheckFailure("negative-control",
                               "%s failed as [%s], expected [%s]: %s"
                               % (name, exc.label, label, exc))
        CHECKS["count"] += 1
        return
    raise CheckFailure("negative-control", "%s unexpectedly passed" % name)


def run_claim_A_negative_controls():
    qp = {name: poly for name, (poly, _) in known_q_polynomials().items()}
    zp = {name: poly for name, (poly, _) in known_z_polynomials().items()}
    for method, profile in (("Descartes", profile_q_descartes),
                            ("Sturm", profile_q_sturm)):
        def shape(poly, profile=profile):
            return lambda: require_shape_q(profile(poly), 1, method)
        expect_failure("count-inside", shape(qp["(3q-1)(2q-1)(q^2+1)"]),
                       "two zeros in (0,1), " + method)
        expect_failure("simple", shape(qp["(4q-1)^2(q^2+q+1)"]),
                       "double zero 1/4, " + method)
        expect_failure("count-outside", shape(qp["(3q-1)(2q-3)(q^2+1)"]),
                       "zeros 1/3 and 3/2, " + method)
        expect_failure("q-endpoint", shape(mul([2, -1], [1, -1])),
                       "zero at 1, " + method)
    # A double zero at a non-dyadic point: Sturm sees it as non-simple;
    # Descartes bisection can never certify it and must give up.
    double = mul(mul([3, -1], [3, -1]), [1, 0, 1])
    expect_failure("simple", lambda: require_shape_q(
        profile_q_sturm(double), 1, "Sturm"), "double zero 1/3, Sturm")
    expect_failure("isolation-depth", lambda: require_shape_q(
        profile_q_descartes(double), 1, "Descartes"),
        "double zero 1/3, Descartes")
    for n in (1, 3, 5):
        P2 = mul(P_of_q(n), P_of_q(n))
        expect_failure("simple", lambda P2=P2: require_shape_q(
            profile_q_sturm(P2), 1, "P^2"), "P_%d squared, Sturm" % n)
        expect_failure("isolation-depth", lambda P2=P2: require_shape_q(
            profile_q_descartes(P2), 1, "P^2"), "P_%d squared, Descartes" % n)
    expect_failure("simple", lambda: require_shape_z(
        profile_z_sturm(zp["(4z^2-1)^2(z^2+1)"]), 2, "double"),
        "double zeros +-1/2 in z")
    expect_failure("count-outside", lambda: require_shape_z(
        profile_z_sturm(zp["(z^2-4)(9z^2-1)"]), 2, "outside"),
        "zeros +-2 in z")
    # Dropping the sign alternation leaves no positive zero: odd n fails.
    for n in range(1, 12, 2):
        expect_failure("count-inside",
                       lambda n=n: claim_A_descartes(n, signed=False),
                       "unsigned P_%d, Descartes" % n)
        expect_failure("count-inside",
                       lambda n=n: claim_A_sturm(n, signed=False),
                       "unsigned P_%d, Sturm" % n)
        expect_failure("count-inside", lambda n=n: claim_A_z(n, signed=False),
                       "unsigned p_%d, z" % n)
    # Swapping the parity rule must fail for every n.
    for n in range(1, 9):
        expect_failure("count-inside", lambda n=n: require_shape_q(
            profile_q_descartes(P_of_q(n)), 1 - n % 2, "swapped"),
            "parity-swapped P_%d" % n)


def run_claim_A():
    isolating = {}
    for n in range(1, N_A + 1):
        zeros = claim_A_descartes(n)
        if zeros:
            lo, hi, _ = zeros[0]
            isolating.setdefault((lo, hi), []).append(n)
        if n <= N_S:
            claim_A_sturm(n, zeros)
        if n <= N_Z:
            claim_A_z(n)
    return isolating


# ---------------------------------------------------------------------------
# Claim (B)

def divisor_sums(M):
    s = [0] * (M + 1)
    for d in range(1, M + 1):
        for k in range(d, M + 1, d):
            s[k] += d
    return s


def coloured_partitions_by_recurrence(M, colours):
    sig = divisor_sums(M)
    t = [1] + [0] * M
    for m in range(1, M + 1):
        acc = colours * sum(sig[k] * t[m - k] for k in range(1, m + 1))
        quo, rem = divmod(acc, m)
        check(rem == 0, "t-recurrence", "m=%d: %d not divisible" % (m, acc))
        t[m] = quo
    return t


def coloured_partitions_by_product(M, colours):
    a = [1] + [0] * M
    for _ in range(colours):
        for j in range(1, M + 1):
            for i in range(j, M + 1):
                a[i] += a[i - j]
    return a


def jacobi_sum(t, n, m, weight):
    total = 0
    for j in range(n + 1):
        r = m - tri(j)
        if r < 0:
            break
        total += (-1) ** j * weight(j) * t[r]
    return total


def standard_weight(j):
    return 2 * j + 1


def claim_B(t, weight=standard_weight, strict_from=lambda n: tri(n + 1)):
    zero_cells = 0
    for n in range(1, N_B + 1):
        for m in range(1, M_B + 1):
            v = (-1) ** n * jacobi_sum(t, n, m, weight)
            check(v >= 0, "B-sign", "n=%d m=%d: (-1)^n S = %d < 0" % (n, m, v))
            if m >= strict_from(n):
                check(v > 0, "B-strict",
                      "n=%d m=%d: (-1)^n S = 0 with m >= threshold" % (n, m))
            if v == 0:
                zero_cells += 1
    return zero_cells


def run_claim_B():
    t = coloured_partitions_by_recurrence(M_B, 3)
    direct = coloured_partitions_by_product(M_B, 3)
    for m in range(M_B + 1):
        check(t[m] == direct[m], "t-crosscheck",
              "m=%d: recurrence %d, product %d" % (m, t[m], direct[m]))
    for m, v in enumerate([1, 3, 9, 22]):    # expanded by hand
        check(t[m] == v, "t-small", "t(%d) = %d, expected %d" % (m, t[m], v))
    # Jacobi: (q;q)^3 = sum_j (-1)^j (2j+1) q^{T_j}, so the full sum is [m==0].
    for m in range(M_B + 1):
        full = jacobi_sum(t, M_B, m, standard_weight)
        check(full == (1 if m == 0 else 0), "t-jacobi",
              "m=%d: full Jacobi convolution = %d" % (m, full))
    zero_cells = claim_B(t)
    # By Jacobi, the truncated sum is 0 exactly when 1 <= m < T_{n+1}.
    expected_zero = sum(min(M_B, tri(n + 1) - 1) for n in range(1, N_B + 1))
    check(zero_cells == expected_zero, "B-zero-cells",
          "%d zero cells, expected %d" % (zero_cells, expected_zero))
    return t, zero_cells


def run_claim_B_negative_controls(t):
    for j0 in range(0, N_B):
        w = lambda j, j0=j0: 2 * j + 3 if j == j0 else 2 * j + 1
        expect_failure("B-sign", lambda w=w: claim_B(t, weight=w),
                       "weight of j=%d raised to 2j+3" % j0)
    expect_failure("B-strict",
                   lambda: claim_B(t, strict_from=lambda n: tri(n)),
                   "strictness demanded from T_n")
    for colours in (2, 4):
        expect_failure("B-sign", lambda c=colours: claim_B(
            coloured_partitions_by_recurrence(M_B, c)),
            "%d-coloured partitions" % colours)


# ---------------------------------------------------------------------------

def main():
    start = time.process_time()
    run_root_counter_controls()
    isolating = run_claim_A()
    run_claim_A_negative_controls()
    checks_A = CHECKS["count"]
    t, zero_cells = run_claim_B()
    run_claim_B_negative_controls(t)
    checks_B = CHECKS["count"] - checks_A
    elapsed = time.process_time() - start
    print("claim (A) verified for 1 <= n <= %d (Descartes bisection); "
          "Sturm in q agrees for n <= %d, Sturm in z for n <= %d"
          % (N_A, N_S, N_Z))
    print("  zero q0 = z0^2 of P_n for odd n isolated in: " + "; ".join(
        "(%s, %s) n=%s" % (lo, hi, ",".join(map(str, ns)) if len(ns) < 4
                            else "%d..%d odd" % (ns[0], ns[-1]))
        for (lo, hi), ns in sorted(isolating.items())))
    print("claim (B) verified for 1 <= n <= %d, 1 <= m <= %d; the sum is 0 in "
          "%d cells, exactly those with m < T_{n+1}" % (N_B, M_B, zero_cells))
    print("checks passed: %d (A: %d, B: %d), negative controls included"
          % (checks_A + checks_B, checks_A, checks_B))
    print("cpu seconds: %.1f" % elapsed)
    return 0


if __name__ == "__main__":
    sys.exit(main())
