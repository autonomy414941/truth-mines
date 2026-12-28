"""Negative controls for the certificates.

A certificate needs three things (positivity_certificate.certify): the main inequality
`bound < 1` for the exceptional-eigenvalue upper bound, `S[g] > 0`, and a positive value of the audit
`S[f * f]` at a second function.  Each control feeds the pipeline with input that is known
to be wrong, and requires the rejection to come from the condition named here.

A. Extra spectrum below 1/4.  The main inequality must not be obtained, while both
   positivity conditions still hold.
   A1. the constant function (eigenvalue 0) is left in the trivial even class;
   A2. an exceptional eigenvalue 1/4 - t^2 is planted: h(it) is added to the class trace.
   The main inequality is not obtained in one of two ways: the bound is at least 1, or
   the chosen test function has no certified positive lower bound on the exceptional
   range, and then there is no bound.  The script prints how often each case occurs.

B. Wrong arithmetic input.  The audit must fail.  The main inequality alone does not see
   these errors: the script counts the classes in which the audit fails and requires that
   the main inequality still holds in more than half of them.
   B1. the class number weight of one discriminant is doubled;
   B2. the elliptic terms are dropped, all of them or only those of the cosets W_Q, Q > 1;
   B3. the local factor at the prime 5 is doubled in the cosets W_Q with 5 | Q;
   B4. the sum over prime powers of the continuous spectrum is dropped (level 1);
   B5. the sign of W_5 is reversed in the local term of the continuous spectrum (level 5).

C. The limit of these controls.  The conditions detect errors that are large enough to
   destroy positivity, not every error.  A doubled class number weight at the
   discriminants 285 or 357 changes the class traces of level 1 (its terms lie in the last
   knots of the support of the test functions used here), and all three conditions still
   hold.  The script requires this outcome, so that the limit is on record.  The weights
   themselves are compared with Dirichlet's class number formula in
   verify_arithmetic_core.py.

For a level with at least two prime factors the terms of B4 and B5 cancel in the newform
sieve, so these two controls use the levels 1 and 5.  The unchanged input is accepted in
every case.
"""
import sys
from fractions import Fraction

import ball
import class_trace
import level_certificates
import positivity_certificate
from class_trace import TraceEngine

SIZE = 12
COUNT = 2 * SIZE - 1
DELTA = level_certificates.DELTA
ACCEPTED = (True, True, True)


def conditions(result):
    """(main inequality holds, S[g] > 0, audit > 0)."""
    main = result["bound"] is not None and result["bound"] < 1
    return main, result["form"][0] > 0, result["audit"][0] > 0


def level_conditions(engine, level, **kwargs):
    """{(signs, parity): conditions} for the classes of a level."""
    results = level_certificates.certify_level(engine, level, SIZE, **kwargs)
    for _, _, result in results:
        if result["certified"] != (conditions(result) == ACCEPTED):
            raise RuntimeError("the certified flag does not agree with its three conditions")
    return {(signs, parity): conditions(result) for signs, parity, result in results}


def class_vectors(engine, level):
    """The class traces of a level, one vector of enclosures for each class."""
    primes = level_certificates.prime_factors(level)
    cosets = engine.coset_vectors(primes, COUNT)
    return [engine.class_vector(primes, eps, parity, COUNT, cosets)
            for eps, parity in level_certificates.classes(primes)]


AUDIT_FAILURES = {"classes": 0, "main inequality holds": 0}


def require_audit_failures(name, found, expected):
    """The classes whose audit fails must be exactly the expected ones."""
    failed = sorted(key for key, value in found.items() if not value[2])
    if failed != sorted(expected):
        raise RuntimeError("%s: the audit fails in %r, expected %r" % (name, failed, sorted(expected)))
    AUDIT_FAILURES["classes"] += len(failed)
    AUDIT_FAILURES["main inequality holds"] += sum(1 for key in failed if found[key][0])


class DoubledWeight(TraceEngine):
    """The class number weight of one discriminant is doubled."""

    def __init__(self, disc):
        super().__init__(DELTA, COUNT)
        self.doubled = disc

    def regulators(self, disc):
        found = super().regulators(disc)
        if disc == self.doubled:
            return {g: ball.mul_int(weight, 2) for g, weight in found.items()}
        return found


class NoEllipticAboveOne(TraceEngine):
    """The elliptic terms of the cosets W_Q with Q > 1 are dropped."""

    def coset_vectors(self, level_primes, mcount, sieve=True):
        found = super().coset_vectors(level_primes, mcount, sieve)
        return {inside: (plus, minus, ell if not inside else [class_trace.ZERO] * mcount)
                for inside, (plus, minus, ell) in found.items()}


class NoPrimePowerSum(TraceEngine):
    """The sum over prime powers of the continuous spectrum is dropped."""

    def mangoldt_sum(self):
        return [class_trace.ZERO] * self.count


class ReversedLocalSign(TraceEngine):
    """The local term of the continuous spectrum uses the opposite Atkin-Lehner sign."""

    def local_sum(self, p, sign):
        return super().local_sum(p, -sign)


def planted_transform(t):
    """Enclosures of int B_m(u) e^(-tu) du = delta^2 (sinh(a)/a)^4 cosh(m delta t), a = delta t / 2."""
    a = DELTA * t / 2
    e = ball.exp(ball.from_exact(a))
    sinh = ball.mul_fraction(ball.sub(e, ball.inv(e)), 1, 2)
    ratio = ball.mul_fraction(sinh, a.denominator, a.numerator)
    square = ball.mul(ratio, ratio)
    front = ball.mul_fraction(ball.mul(square, square), (DELTA * DELTA).numerator, (DELTA * DELTA).denominator)
    out = []
    for m in range(COUNT):
        em = ball.exp(ball.from_exact(m * DELTA * t))
        cosh = ball.mul_fraction(ball.add(em, ball.inv(em)), 1, 2)
        out.append(ball.mul(front, cosh))
    return out


def main():
    clean = TraceEngine(DELTA, COUNT)
    for level in (1, 2, 5, 6, 30):
        if any(value != ACCEPTED for value in level_conditions(clean, level).values()):
            raise RuntimeError("unchanged input rejected at level %d" % level)
    if any(value != ACCEPTED for value in level_conditions(clean, 6, sieve=False).values()):
        raise RuntimeError("unchanged input without the sieve rejected at level 6")
    print("unchanged input: every class of the levels 1, 2, 5, 6 and 30 is accepted")

    # A1. the constant function is kept: the main inequality fails in the trivial even class only
    spoiled = (False, True, True)
    found = level_conditions(clean, 1, keep_constant=True)
    if found != {((), 0): spoiled, ((), 1): ACCEPTED}:
        raise RuntimeError("A1, level 1: %r" % found)
    found = level_conditions(clean, 6, sieve=False, keep_constant=True)
    if found.pop(((1, 1), 0)) != spoiled or any(value != ACCEPTED for value in found.values()):
        raise RuntimeError("A1, level 6 without the sieve: unexpected outcome")
    print("A1: with the constant function the main inequality fails in the trivial even class, and only there")

    # A2. a planted exceptional eigenvalue: the main inequality is not obtained in any class
    planted = 0
    without_bound = 0
    for level in (1, 6, 30):
        primes = level_certificates.prime_factors(level)
        cosets = clean.coset_vectors(primes, COUNT)
        for eps, parity in level_certificates.classes(primes):
            vector = clean.class_vector(primes, eps, parity, COUNT, cosets)
            for t in (Fraction(1, 20), Fraction(3, 10), Fraction(9, 20)):
                changed = [ball.add(v, w) for v, w in zip(vector, planted_transform(t))]
                result = positivity_certificate.certify(changed, SIZE, DELTA)
                if conditions(result) != spoiled:
                    raise RuntimeError("A2: planted eigenvalue t = %s at level %d" % (t, level))
                planted += 1
                if result["bound"] is None:
                    without_bound += 1
    print("A2: %d planted exceptional eigenvalues: the main inequality is never obtained"
          " (%d times no bound, %d times a bound of at least 1)" % (planted, without_bound, planted - without_bound))

    # B1. one class number weight doubled: the audit fails in every class
    for disc in (5, 8, 12, 21, 77, 221):
        require_audit_failures("B1, discriminant %d" % disc, level_conditions(DoubledWeight(disc), 1),
                               [((), 0), ((), 1)])
    found = level_conditions(DoubledWeight(4 * 6), 6)          # reflections of the coset of W_6
    require_audit_failures("B1, discriminant 24", found, list(found))
    still = sum(1 for value in found.values() if value[0])
    print("B1: doubled class number weights (discriminants 5, 8, 12, 21, 77, 221, 24): the audit fails in every"
          " class; at level 6 the main inequality still holds in %d of 8 classes" % still)

    # B2. elliptic terms dropped
    broken = TraceEngine(DELTA, COUNT)
    broken.basis.elliptic = {key: [(0, 0)] * len(row) for key, row in broken.basis.elliptic.items()}
    require_audit_failures("B2, level 1", level_conditions(broken, 1), [((), 0), ((), 1)])
    require_audit_failures("B2, level 6", level_conditions(broken, 6),
                           [((1, -1), 0), ((-1, -1), 0), ((1, -1), 1), ((-1, -1), 1)])
    partly = NoEllipticAboveOne(DELTA, COUNT)
    require_audit_failures("B2, Q > 1, level 2", level_conditions(partly, 2), [((1,), 0), ((1,), 1)])
    require_audit_failures("B2, Q > 1, level 6", level_conditions(partly, 6),
                           [((1, -1), 0), ((-1, -1), 0), ((1, -1), 1), ((-1, -1), 1)])
    print("B2: without the elliptic terms the audit fails at level 1, and at level 6 in the classes with W_3 = -1;"
          " the same classes of level 6, and the classes of level 2 with W_2 = 1, fail when only the terms of"
          " the cosets W_Q, Q > 1, are dropped")

    # B3. local factor doubled when 5 | Q
    original = class_trace.local_factor

    def doubled_at_five(disc, g, inside, outside, sieve=True):
        value = original(disc, g, inside, outside, sieve)
        return 2 * value if 5 in inside else value

    class_trace.local_factor = doubled_at_five
    try:
        found = level_conditions(TraceEngine(DELTA, COUNT), 5)
    finally:
        class_trace.local_factor = original
    require_audit_failures("B3", found, list(found))
    print("B3: with a doubled local factor at 5 the audit fails in every class of level 5")

    # B4, B5. terms of the continuous spectrum
    require_audit_failures("B4", level_conditions(NoPrimePowerSum(DELTA, COUNT), 1), [((), 0)])
    require_audit_failures("B5", level_conditions(ReversedLocalSign(DELTA, COUNT), 5), [((1,), 0), ((-1,), 0)])
    print("B4, B5: wrong terms of the continuous spectrum: the audit fails in the even classes of levels 1 and 5")
    if 2 * AUDIT_FAILURES["main inequality holds"] <= AUDIT_FAILURES["classes"]:
        raise RuntimeError("B: the main inequality fails in most classes where the audit fails: %r" % AUDIT_FAILURES)
    print("B: in %d of the %d classes where the audit fails, the main inequality still holds"
          % (AUDIT_FAILURES["main inequality holds"], AUDIT_FAILURES["classes"]))

    # C. the limit: a doubled weight near the end of the support changes the traces and is not detected
    unchanged = class_vectors(clean, 1)
    for disc in (285, 357):
        doubled = DoubledWeight(disc)
        moved = sum(1 for before, after in zip(unchanged, class_vectors(doubled, 1))
                    for a, b in zip(before, after) if a != b)
        if moved == 0:
            raise RuntimeError("C: discriminant %d does not enter the class traces of level 1" % disc)
        if any(value != ACCEPTED for value in level_conditions(doubled, 1).values()):
            raise RuntimeError("C: the doubled weight of discriminant %d is detected; update the docstring" % disc)
    print("C: LIMIT: doubled class number weights at the discriminants 285 and 357 change the class traces of"
          " level 1 and are not detected by any of the three conditions")

    print("PASS: all negative controls behave as required")
    return 0


if __name__ == "__main__":
    sys.exit(main())
