"""Exact real algebraic numbers for the classification.

A real algebraic number is a root of an irreducible integer polynomial m isolated in a rational interval (a, b]
with m(a) m(b) < 0 or m(b) = 0.  Signs of integer polynomials at such numbers are decided by a zero test (m divides
the polynomial) and otherwise by refining the interval until an interval evaluation excludes zero.  A number
u + v sqrt(d) with rational u, v, d is compared with zero by squaring.
"""
from fractions import Fraction

import sympy

X = sympy.Symbol("x")


def to_poly(p, x=X):
    return sympy.Poly(p, x, domain="QQ")


def interval_eval(coeffs, lo, hi):
    """Bounds of a polynomial (coefficients from the highest degree) on [lo, hi] by interval Horner."""
    a = b = Fraction(0)
    for c in coeffs:
        cands = (a * lo, a * hi, b * lo, b * hi)
        a, b = min(cands) + c, max(cands) + c
    return a, b


class RealRoot:
    """The unique root of the irreducible polynomial m in (lo, hi]."""

    def __init__(self, m, lo, hi):
        self.m = to_poly(m)
        self.lo, self.hi = Fraction(lo), Fraction(hi)
        self.mc = [Fraction(int(c.p), int(c.q)) for c in self.m.all_coeffs()]

    def m_at(self, x):
        v = Fraction(0)
        for c in self.mc:
            v = v * x + c
        return v

    def refine(self):
        mid = (self.lo + self.hi) / 2
        if self.m_at(mid) == 0:
            self.lo = self.hi = mid
        elif (self.m_at(self.lo) > 0) == (self.m_at(mid) > 0) and self.m_at(self.lo) != 0:
            self.lo = mid
        else:
            self.hi = mid

    def sign(self, p):
        """Sign of the polynomial p (in x) at the root."""
        p = to_poly(p)
        if p.is_zero:
            return 0
        if p.rem(self.m).is_zero:
            return 0
        pc = [Fraction(int(c.p), int(c.q)) for c in p.all_coeffs()]
        for _ in range(4000):
            if self.lo == self.hi:
                v = Fraction(0)
                for c in pc:
                    v = v * self.lo + c
                return (v > 0) - (v < 0)
            lo, hi = interval_eval(pc, self.lo, self.hi)
            if lo > 0:
                return 1
            if hi < 0:
                return -1
            self.refine()
        raise RuntimeError("sign not decided")

    def __float__(self):
        return float((self.lo + self.hi) / 2)


def irreducible_factors(polys):
    """Distinct irreducible factors of positive degree, primitive with positive leading coefficient."""
    out = {}
    for p in polys:
        p = to_poly(p)
        if p.is_zero or p.degree() < 1:
            continue
        for q, _ in p.factor_list()[1]:
            if q.degree() < 1:
                continue
            q = sympy.Poly(q.as_expr(), X).primitive()[1]
            if q.LC() < 0:
                q = -q
            out[str(q.as_expr())] = q
    return [out[k] for k in sorted(out)]


def real_roots(*polys):
    """Distinct real roots of the given polynomials, in increasing order, with disjoint isolating intervals."""
    out = []
    for q in irreducible_factors(polys):
        for (lo, hi), _ in q.intervals():
            r = RealRoot(q, Fraction(int(lo.p), int(lo.q)), Fraction(int(hi.p), int(hi.q)))
            # a rational root at an end of its interval is the root itself
            if r.lo != r.hi and r.m_at(r.lo) == 0:
                r.hi = r.lo
            elif r.lo != r.hi and r.m_at(r.hi) == 0:
                r.lo = r.hi
            out.append(r)
    # roots of different irreducible factors are different numbers: refine until a gap separates the intervals
    changed = True
    while changed:
        changed = False
        out.sort(key=lambda r: (r.lo, r.hi))
        for r1, r2 in zip(out, out[1:]):
            if r2.lo <= r1.hi:
                if r1.lo == r1.hi == r2.lo == r2.hi:
                    raise RuntimeError("two factors share a root")
                r1.refine(); r2.refine(); changed = True
    return out


def sqrt_sign(u, v, d):
    """Sign of u + v sqrt(d) for rationals u, v and d >= 0."""
    su, sv = (u > 0) - (u < 0), (v > 0) - (v < 0)
    if d == 0 or sv == 0:
        return su
    if su == 0 or su == sv:
        return sv if su == 0 else su
    # opposite signs: compare u^2 with v^2 d
    diff = u * u - v * v * d
    return su if diff > 0 else (sv if diff < 0 else 0)
