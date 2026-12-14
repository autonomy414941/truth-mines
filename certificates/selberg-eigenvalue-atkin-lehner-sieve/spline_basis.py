"""Even cubic B-spline test functions and rigorous values of the trace formula functionals.

The test functions are g = f * f with f an even piecewise linear function with
knots at the multiples of delta.  Such a g is a combination of the functions

    B_m(u) = (B(u - m delta) + B(u + m delta)) / 2,    B(u) = delta * beta(u / delta),

where beta is the cubic B-spline with knots -2, -1, 0, 1, 2 (the convolution
square of the hat function of height 1 on [-1, 1]).  This module encloses, for
every m, the values of the linear functionals of the trace formula on B_m.
All enclosures are balls of the module ``ball``.
"""
from fractions import Fraction
from math import comb, factorial

import ball

BETA_PIECES = {
    -2: (Fraction(4, 3), Fraction(2), Fraction(1), Fraction(1, 6)),
    -1: (Fraction(2, 3), Fraction(0), Fraction(-1), Fraction(-1, 2)),
    0: (Fraction(2, 3), Fraction(0), Fraction(-1), Fraction(1, 2)),
    1: (Fraction(4, 3), Fraction(-2), Fraction(1), Fraction(-1, 6)),
}
ELLIPTIC_SIN2 = (Fraction(1), Fraction(3, 4), Fraction(1, 2), Fraction(1, 4))
ZERO = (0, 0)


def beta_exact(w):
    """beta(w) for a Fraction w."""
    w = abs(Fraction(w))
    if w >= 2:
        return Fraction(0)
    if w >= 1:
        return (2 - w) ** 3 / 6
    return Fraction(2, 3) - w * w + w ** 3 / 2


def shift_polynomial(coeffs, shift):
    """Coefficients in t of p(t + shift)."""
    out = [Fraction(0)] * len(coeffs)
    for i, c in enumerate(coeffs):
        if c:
            for low in range(i + 1):
                out[low] += c * comb(i, low) * shift ** (i - low)
    return out


def local_piece(m, k):
    """Coefficients in t = v - k of b_m(v) = (beta(v - m) + beta(v + m)) / 2 for k <= v <= k + 1."""
    out = [Fraction(0)] * 4
    for centre in (m, -m):
        idx = k - centre
        if idx in BETA_PIECES:
            piece = BETA_PIECES[idx]
            shifted = shift_polynomial(piece, Fraction(idx))
            for i in range(4):
                out[i] += shifted[i] / 2
    return out


def series_reciprocal(c, terms):
    """First ``terms`` coefficients of 1 / (c[0] + c[1] y + ...), c[0] != 0."""
    out = [Fraction(1) / c[0]]
    for n in range(1, terms):
        acc = Fraction(0)
        for k in range(1, n + 1):
            if k < len(c):
                acc += c[k] * out[n - k]
        out.append(-acc / c[0])
    return out


def series_product(a, b, terms):
    out = [Fraction(0)] * terms
    for i, x in enumerate(a[:terms]):
        if x:
            for j, y in enumerate(b[:terms - i]):
                out[i + j] += x * y
    return out


def horner(coeffs, t):
    """Ball for sum coeffs[i] t^i with exact coefficients and a ball t."""
    acc = ball.from_exact(coeffs[-1])
    for c in reversed(coeffs[:-1]):
        acc = ball.add(ball.mul(acc, t), ball.from_exact(c))
    return acc


class SplineBasis:
    """The functions B_0 .. B_(count-1) with knot spacing delta (a Fraction in [1/64, 1/2])."""

    def __init__(self, delta, count):
        self.delta = Fraction(delta)
        # the lower limit keeps e^(-delta/2) well below 1, so that the series loops end
        if not Fraction(1, 64) <= self.delta <= Fraction(1, 2):
            raise ValueError("delta must lie in [1/64, 1/2]")
        self.count = count
        self.last_knot = count + 1
        self.support = self.last_knot * self.delta
        self._local = {}
        self._global = {}
        for m in range(count):
            for k in range(max(0, m - 2), m + 2):
                loc = local_piece(m, k)
                self._local[(m, k)] = loc
                in_v = shift_polynomial(loc, Fraction(-k))
                self._global[(m, k)] = [self.delta * in_v[i] / self.delta ** i for i in range(4)]
        self.value_at_zero = [self.delta * (beta_exact(m) + beta_exact(-m)) / 2 for m in range(count)]
        self._tail = self._tail_tables()
        self._taylor = self._taylor_tables()
        self._exp_half = [ball.exp(ball.from_exact(k * self.delta / 2)) for k in range(self.last_knot + 1)]
        self._build_functionals()

    # ----- kernels away from zero: exponential series -----

    def _tail_tables(self):
        """tables[name][i][k]: enclosure of int_{u_k}^infty t^i K(t) dt at the knots u_k = k delta, k >= 1.

        K is 1/sinh(t/2) = 2 sum_{j odd} e^{-jt/2} ('sinh'), 1/(e^t - 1) = sum_{j even} e^{-jt/2}
        ('bose'), or cosh(t/2)/(sinh^2(t/2) + s2) = 2 sum_{n>=0} V_n e^{-(2n+1)t/2} (key s2), where
        V_n = U_n(c) + U_(n-1)(c) with U the Chebyshev polynomials of the second kind and
        c = 1 - 2 s2.  All coefficients are at most 4 in absolute value.
        """
        names = ("sinh", "bose") + ELLIPTIC_SIN2
        tables = {name: [[None] * (self.last_knot + 1) for _ in range(4)] for name in names}
        for k in range(1, self.last_knot + 1):
            u = k * self.delta
            q = ball.exp(ball.from_exact(-u / 2))
            qpow = ball.from_int(1)
            acc = {name: [ZERO] * 4 for name in names}
            cheb = {s2: (1, 0) for s2 in ELLIPTIC_SIN2}      # (U_n, U_(n-1)), n = 0
            j = 0
            while True:
                j += 1
                qpow = ball.mul(qpow, q)
                if qpow[1] < (1 << 20) and j >= 2:
                    break
                c = Fraction(j, 2)
                polys = (1 / c,
                         u / c + 1 / c ** 2,
                         u * u / c + 2 * u / c ** 2 + 2 / c ** 3,
                         u ** 3 / c + 3 * u * u / c ** 2 + 6 * u / c ** 3 + 6 / c ** 4)
                terms = [ball.mul_fraction(qpow, p.numerator, p.denominator) for p in polys]
                if j % 2 == 0:
                    row = acc["bose"]
                    for i in range(4):
                        row[i] = ball.add(row[i], terms[i])
                    continue
                row = acc["sinh"]
                for i in range(4):
                    row[i] = ball.add(row[i], ball.mul_int(terms[i], 2))
                for s2 in ELLIPTIC_SIN2:
                    un, prev = cheb[s2]
                    coef = 2 * (un + prev)
                    if coef:
                        row = acc[s2]
                        for i in range(4):
                            row[i] = ball.add(row[i], ball.mul_int(terms[i], coef))
                    two_c = int(2 - 4 * s2)
                    cheb[s2] = (two_c * un - prev, un)
            # omitted terms j' >= j: |coefficient| <= 4 and, as j'/2 >= 1,
            # int_u^infty t^i e^{-j't/2} dt <= e^{-j'u/2} P_i(u)
            geometric = ball.div((qpow[1], qpow[1]), ball.sub(ball.from_int(1), q))
            bounds = (Fraction(1), u + 1, u * u + 2 * u + 2, u ** 3 + 3 * u * u + 6 * u + 6)
            for i in range(4):
                extra = ball.mul_fraction(geometric, 4 * bounds[i].numerator, bounds[i].denominator)[1] + 1
                for name in names:
                    tables[name][i][k] = ball.widen(acc[name][i], extra)
        return tables

    def _moment(self, name, i, k):
        """Enclosure of int_{u_k}^{u_(k+1)} t^i K(t) dt for k >= 1."""
        table = self._tail[name][i]
        return ball.sub(table[k], table[k + 1])

    # ----- kernels on the first interval: Taylor series with Cauchy bounds -----

    def _taylor_tables(self):
        """Exact Taylor coefficients at 0 and tail bounds on [0, delta].

        'ks' is u / sinh(u/2), 'kb' is u / (e^u - 1), the key s2 is
        cosh(u/2) / (sinh^2(u/2) + s2).  Each entry is (coefficients, tail), where
        |K(u) - sum coefficients[n] u^n| <= tail for 0 <= u <= delta.  The tail bound is
        M (delta/rho)^(N+1) / (1 - delta/rho) with |K| <= M on the circle |u| = rho:
        ks: rho = 3, M = 16/5 >= pi (|z / sinh z| <= pi/2 for |z| <= pi/2);
        kb: rho = 3, M = 36/5 >= e^(3/2) pi/2;
        s2: rho = 3/4, M = cosh(3/8) / (1/4 - sinh^2(3/8)).
        """
        delta = self.delta
        e = ball.exp(ball.from_exact(Fraction(3, 8)))
        einv = ball.inv(e)
        cosh = ball.mul_fraction(ball.add(e, einv), 1, 2)
        sinh = ball.mul_fraction(ball.sub(e, einv), 1, 2)
        denom = ball.sub(ball.from_exact(Fraction(1, 4)), ball.mul(sinh, sinh))
        if not ball.is_positive(denom):
            raise RuntimeError("Cauchy radius check failed")
        m_ell = ball.upper_fraction(ball.div(cosh, denom))
        out = {}

        def degree_for(m_bound, rho):
            ratio = delta / rho
            n = 0
            while m_bound * ratio ** (n + 1) / (1 - ratio) * ball.ONE >= 1:
                n += 1
            return n, m_bound * ratio ** (n + 1) / (1 - ratio)

        # ks(u) = 2 / sum_n (u^2)^n / (4^n (2n+1)!)
        n_ks, tail_ks = degree_for(Fraction(16, 5), Fraction(3))
        half = n_ks // 2 + 1
        rec = series_reciprocal([Fraction(1, 4 ** n * factorial(2 * n + 1)) for n in range(half)], half)
        coeffs = [Fraction(0)] * (2 * half)
        for n in range(half):
            coeffs[2 * n] = 2 * rec[n]
        out["ks"] = (coeffs[:n_ks + 1], tail_ks)
        # kb(u) = 1 / sum_n u^n / (n+1)!
        n_kb, tail_kb = degree_for(Fraction(36, 5), Fraction(3))
        rec = series_reciprocal([Fraction(1, factorial(n + 1)) for n in range(n_kb + 1)], n_kb + 1)
        out["kb"] = (rec, tail_kb)
        # elliptic kernels in y = u^2
        n_el, tail_el = degree_for(m_ell, Fraction(3, 4))
        half = n_el // 2 + 1
        num = [Fraction(1, 4 ** n * factorial(2 * n)) for n in range(half)]
        for s2 in ELLIPTIC_SIN2:
            den = [s2] + [Fraction(1, 2 * factorial(2 * n)) for n in range(1, half)]
            quot = series_product(num, series_reciprocal(den, half), half)
            coeffs = [Fraction(0)] * (2 * half)
            for n in range(half):
                coeffs[2 * n] = quot[n]
            out[s2] = (coeffs[:n_el + 1], tail_el)
        return out

    def _first_interval(self, poly, name):
        """Enclosure of int_0^delta poly(u) K(u) du for an exact polynomial poly."""
        coeffs, tail = self._taylor[name]
        delta = self.delta
        exact = Fraction(0)
        for n, a in enumerate(coeffs):
            if a:
                for i, p in enumerate(poly):
                    if p:
                        exact += a * p * delta ** (n + i + 1) / (n + i + 1)
        err = delta * sum(abs(p) * delta ** i for i, p in enumerate(poly)) * tail
        err_units = (err.numerator * ball.ONE) // err.denominator + 1
        return ball.widen(ball.from_exact(exact), err_units)

    # ----- functionals -----

    def _cosh_integral(self, m):
        """Enclosure of 2 int_0^infty B_m(u) cosh(u/2) du."""
        total = ZERO
        for k in range(max(0, m - 2), m + 2):
            p = self._global[(m, k)]
            for sign in (1, -1):
                c = Fraction(sign, 2)
                for end, weight in ((k + 1, 1), (k, -1)):
                    u = end * self.delta
                    e = self._exp_half[end] if sign == 1 else ball.inv(self._exp_half[end])
                    poly_value = Fraction(0)
                    for i in range(4):
                        if p[i]:
                            inner = Fraction(0)
                            for low in range(i + 1):
                                inner += ((-1) ** low * Fraction(factorial(i), factorial(i - low))
                                          * u ** (i - low) / c ** (low + 1))
                            poly_value += p[i] * inner
                    poly_value *= weight
                    total = ball.add(total, ball.mul_fraction(e, poly_value.numerator, poly_value.denominator))
        return total

    def _build_functionals(self):
        delta = self.delta
        gamma = ball.euler_const()
        log2 = ball.log2_const()
        one = ball.from_int(1)
        e_delta = ball.exp(ball.from_exact(-delta))
        log_one_minus = ball.log(ball.sub(one, e_delta))                      # log(1 - e^-delta)
        e_half = ball.exp(ball.from_exact(-delta / 2))
        log_tanh = ball.log(ball.div(ball.sub(one, e_half), ball.add(one, e_half)))   # log tanh(delta/4)
        self.identity = []
        self.psi_one = []
        self.psi_half = []
        self.constant = []
        self.elliptic = {s2: [] for s2 in ELLIPTIC_SIN2}
        for m in range(self.count):
            g0 = self.value_at_zero[m]
            ident = ZERO
            bose = ZERO
            sinh = ZERO
            ell = {s2: ZERO for s2 in ELLIPTIC_SIN2}
            for k in range(max(0, m - 2), m + 2):
                p = self._global[(m, k)]
                if k == 0:
                    if p[1] != 0 or p[0] != g0:
                        raise RuntimeError("first piece is not even")
                    ident = ball.add(ident, self._first_interval([2 * p[2], 3 * p[3]], "ks"))
                    bose = ball.add(bose, self._first_interval([Fraction(0), p[2], p[3]], "kb"))
                    sinh = ball.add(sinh, self._first_interval([Fraction(0), p[2], p[3]], "ks"))
                    for s2 in ELLIPTIC_SIN2:
                        ell[s2] = ball.add(ell[s2], self._first_interval(p, s2))
                    continue
                for i in range(4):
                    if not p[i]:
                        continue
                    num, den = p[i].numerator, p[i].denominator
                    if i >= 1:
                        ident = ball.add(ident, ball.mul_fraction(self._moment("sinh", i - 1, k), i * num, den))
                    bose = ball.add(bose, ball.mul_fraction(self._moment("bose", i, k), num, den))
                    sinh = ball.add(sinh, ball.mul_fraction(self._moment("sinh", i, k), num, den))
                    for s2 in ELLIPTIC_SIN2:
                        ell[s2] = ball.add(ell[s2], ball.mul_fraction(self._moment(s2, i, k), num, den))
            g0_ball = ball.from_exact(g0)
            self.identity.append(ball.mul_int(ident, -2))
            # (1/2pi) int h(r) psi(1 + ir) dr
            a1 = ball.neg(ball.add(ball.mul(gamma, g0_ball), bose))
            a1 = ball.sub(a1, ball.mul(g0_ball, log_one_minus))
            self.psi_one.append(a1)
            # (1/2pi) int h(r) psi(1/2 + ir) dr
            a2 = ball.neg(ball.add(ball.mul(ball.add(gamma, ball.mul_int(log2, 2)), g0_ball),
                                   ball.mul_fraction(sinh, 1, 2)))
            a2 = ball.sub(a2, ball.mul(g0_ball, log_tanh))
            self.psi_half.append(a2)
            self.constant.append(self._cosh_integral(m))
            for s2 in ELLIPTIC_SIN2:
                self.elliptic[s2].append(ball.mul_fraction(ell[s2], 1, 2))

    # ----- point values -----

    def values_at(self, u):
        """[(m, enclosure of B_m(u))] for every m < count with B_m not identically 0 near the ball u >= 0."""
        delta = self.delta
        v = ball.mul_fraction(u, delta.denominator, delta.numerator)
        if v[0] < 0:
            raise ValueError("negative argument")
        k_lo = v[0] >> ball.PREC
        k_hi = v[1] >> ball.PREC
        if k_hi > k_lo + 1:
            raise ValueError("argument ball is too wide")
        out = []
        for m in range(max(0, k_lo - 1), min(self.count, k_hi + 3)):
            parts = []
            for k in (k_lo, k_hi):
                loc = self._local.get((m, k))
                lo = max(v[0], k << ball.PREC) - (k << ball.PREC)
                hi = min(v[1], (k + 1) << ball.PREC) - (k << ball.PREC)
                if loc is None:
                    parts.append(ZERO)
                else:
                    parts.append(horner(loc, (lo, hi)))
                if k_hi == k_lo:
                    break
            val = parts[0] if len(parts) == 1 else ball.hull(parts[0], parts[1])
            if val != ZERO:
                out.append((m, ball.mul_fraction(val, delta.numerator, delta.denominator)))
        return out
