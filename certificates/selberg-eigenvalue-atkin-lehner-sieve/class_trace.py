"""Rigorous trace formula for the Atkin-Lehner sign and parity classes of squarefree level.

For a squarefree level N, signs eps_p (p | N) and a parity, the class is the set
of Maass newforms f of level N and trivial character with W_p f = eps_p f for all
p | N and f(-conj z) = (-1)^parity f(z).  For an even test function g with
h(r) = int g(u) e^{iru} du this module encloses

    S_new[g] = sum over the newforms f of the class of h(r_f),

evaluated on the spline basis of ``spline_basis`` via the sieved Selberg trace formula.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

import ball
import reduced_forms
from spline_basis import SplineBasis, ZERO

ROOT_BITS = 128        # fixed point precision of sqrt(disc) in the regulator products
MANTISSA_BITS = 192    # size to which the running products are truncated


def subsets(primes):
    out = []
    for size in range(len(primes) + 1):
        out.extend(combinations(primes, size))
    return out


def product(values):
    out = 1
    for v in values:
        out *= v
    return out


def regulator_sums(disc):
    """{g: enclosure of the sum of log((sqrt(disc) + b) / (sqrt(disc) - b))}.

    The sum is over the reduced forms (a, b, c) of discriminant disc with a > 0 and
    content g.  (It equals h(d) log eps_d for d = disc / g^2, with h the narrow class
    number and eps_d > 1 the generator of the units of norm 1; this is not used.)

    The products prod (r + b) and prod (r - b), r = sqrt(disc), are accumulated as
    truncated integers; every factor and every truncation is rounded down, and the
    relative loss is bounded explicitly by the integer rounding-error envelope below.
    """
    root = isqrt(disc << (2 * ROOT_BITS))        # floor(sqrt(disc) * 2^ROOT_BITS)
    root_bits = isqrt(disc).bit_length() + 1     # sqrt(disc) < 2^root_bits
    state = {}
    for a, b, c in reduced_forms.indefinite_reduced_forms(disc):
        g = gcd(a, b, c)
        st = state.get(g)
        if st is None:
            st = state[g] = [1, 0, 1, 0, 0]      # numerator, exponent, denominator, exponent, factors
        shifted = b << ROOT_BITS
        num = root + shifted
        den = root - shifted
        if den <= 0:
            raise RuntimeError("precision too low for this discriminant")
        if c > a:
            num *= num
            den *= den
            st[4] += 2
        else:
            st[4] += 1
        x = st[0] * num
        excess = x.bit_length() - MANTISSA_BITS
        if excess > 0:
            x >>= excess
            st[1] += excess
        st[0] = x
        x = st[2] * den
        excess = x.bit_length() - MANTISSA_BITS
        if excess > 0:
            x >>= excess
            st[3] += excess
        st[2] = x
    out = {}
    log2 = ball.log2_const()
    for g, (num, enum_, den, eden, count) in state.items():
        # true numerator in [num 2^enum_, num 2^enum_ / (1 - count eta_n)],
        # true denominator in [den 2^eden, den 2^eden / (1 - count eta_d)]
        eta_n = Fraction(1, 1 << ROOT_BITS) + Fraction(1, 1 << (MANTISSA_BITS - 1))
        eta_d = Fraction(1 << root_bits, 1 << (ROOT_BITS + 1)) + Fraction(1, 1 << (MANTISSA_BITS - 1))
        if count * max(eta_n, eta_d) >= Fraction(1, 2):
            raise RuntimeError("precision too low for this discriminant")
        value = ball.add(ball.log(ball.from_fraction(num, den)), ball.mul_int(log2, enum_ - eden))
        slack = 2 * count * max(eta_n, eta_d)
        slack_units = (slack.numerator * ball.ONE) // slack.denominator + 1
        out[g] = ball.widen(value, slack_units)
    return out


def elliptic_class_weights(disc):
    """{g: 2 h(d) / w(d)} for d = disc / g^2 < 0, from the reduced definite forms of content g."""
    out = {}
    for g, count in reduced_forms.definite_class_counts(disc).items():
        d0 = disc // (g * g)
        units = 6 if d0 == -3 else 4 if d0 == -4 else 2
        out[g] = Fraction(2 * count, units)
    return out


def local_factor(disc, g, inside, outside, sieve=True):
    """prod_{p in inside} rho_p * prod_{p in outside} (rho_p / 2 - 1), an exact Fraction.

    rho_p = p + 1 if p | g and 1 + (d/p) otherwise, d = disc / g^2.  With sieve=False the
    factors for the outside primes are rho_p / 2 (the class of all forms, old and new).
    """
    d0 = disc // (g * g)
    num = 1
    for p in inside:
        num *= (p + 1) if g % p == 0 else 1 + reduced_forms.kronecker(d0, p)
        if num == 0:
            return Fraction(0)
    for p in outside:
        rho = (p + 1) if g % p == 0 else 1 + reduced_forms.kronecker(d0, p)
        num *= (rho - 2) if sieve else rho
        if num == 0:
            return Fraction(0)
    return Fraction(num, 2 ** len(outside))


class TraceEngine:
    """Encloses the class traces on the basis B_0 .. B_(count-1) of knot spacing delta."""

    def __init__(self, delta, count, regulators=None):
        self.basis = SplineBasis(delta, count)
        self.count = count
        # class number data depend on the discriminant only, so engines may share them
        self._regulators = {} if regulators is None else regulators
        self._atoms = {}
        self._local_sums = {}
        self._mangoldt = None

    # ----- class number data -----

    def regulators(self, disc):
        found = self._regulators.get(disc)
        if found is None:
            found = regulator_sums(disc)
            self._regulators[disc] = found
        return found

    def release_atoms(self):
        """Forget the lists of conjugacy classes; they are rebuilt on demand."""
        self._atoms.clear()

    # ----- hyperbolic conjugacy classes of the cosets W_Q Gamma_0(N) -----

    def atoms(self, q):
        """[(sigma, disc, factor, first index, values)] for the coset of W_Q, by increasing s.

        sigma = +1: matrices of determinant Q and trace Q s with Q s^2 > 4;
        sigma = -1: matrices of determinant -Q and trace Q s, s >= 1.
        The class has norm N(T) with log N(T) = u = 2 log((s sqrt Q + sqrt(Q s^2 - 4 sigma)) / 2),
        discriminant disc = Q^2 s^2 - 4 sigma Q, factor = 1 / sqrt(Q s^2 - 4 sigma), and
        values = [(m, B_m(u))].  All classes with u below the support of the basis are listed.
        """
        found = self._atoms.get(q)
        if found is not None:
            return found
        support = ball.from_exact(self.basis.support)
        out = []
        s = 0
        while True:
            s += 1
            qs2 = q * s * s
            done = False
            for sigma in (1, -1):
                inner = qs2 - 4 * sigma
                if inner <= 0:
                    continue
                root_inner = ball.sqrt(ball.from_int(inner))
                y = ball.mul_fraction(ball.add(ball.sqrt(ball.from_int(qs2)), root_inner), 1, 2)
                u = ball.mul_int(ball.log(y), 2)
                if u[0] >= support[1]:
                    if sigma == 1:
                        done = True
                    continue
                values = self.basis.values_at(u)
                if values:
                    out.append((sigma, q * q * s * s - 4 * sigma * q, ball.inv(root_inner),
                                values[0][0], values))
            if done:
                break
        self._atoms[q] = out
        return out

    def coset_vectors(self, level_primes, mcount, sieve=True):
        """{Q primes: (plus, minus, elliptic)}, vectors of balls of length mcount.

        plus[m] and minus[m] are the sums over the hyperbolic classes of the coset of W_Q with
        determinant Q and -Q of
            2 * sum_g regulators[g] * local_factor(g) * factor * B_m(u),
        minus also holds the term (1/4) * 2 * sum_g regulators(4Q)[g] local_factor(g) * B_m(0)
        for Q > 1, and elliptic[m] is the sum over the elliptic classes of the coset.
        """
        basis = self.basis
        out = {}
        for inside in subsets(level_primes):
            q = product(inside)
            outside = tuple(p for p in level_primes if p not in inside)
            plus = [ZERO] * mcount
            minus = [ZERO] * mcount
            ell = [ZERO] * mcount
            for sigma, disc, factor, first, values in self.atoms(q):
                if first >= mcount:
                    continue
                if sieve and any(reduced_forms.kronecker(disc, p) == 1 for p in outside):
                    continue
                weight = self._hyperbolic_weight(disc, inside, outside, sieve)
                if weight is None:
                    continue
                weight = ball.mul(weight, factor)
                target = plus if sigma == 1 else minus
                for m, val in values:
                    if m < mcount:
                        target[m] = ball.add(target[m], ball.mul(weight, val))
            if q > 1:
                weight = self._hyperbolic_weight(4 * q, inside, outside, sieve)
                if weight is not None:
                    for m in range(min(mcount, 2)):
                        g0 = basis.value_at_zero[m] / 4
                        minus[m] = ball.add(minus[m], ball.mul_fraction(weight, g0.numerator, g0.denominator))
            classes = [(-4 * q, Fraction(1), 1)]
            if q in (1, 2, 3):
                classes.append((q * q - 4 * q, 1 - Fraction(q, 4), 2))
            for disc, sin2, mult in classes:
                weight = Fraction(0)
                for g, w in elliptic_class_weights(disc).items():
                    weight += w * local_factor(disc, g, inside, outside, sieve)
                weight *= mult
                if weight:
                    row = basis.elliptic[sin2]
                    for m in range(mcount):
                        ell[m] = ball.add(ell[m], ball.mul_fraction(row[m], weight.numerator, weight.denominator))
            out[inside] = (plus, minus, ell)
        return out

    def _hyperbolic_weight(self, disc, inside, outside, sieve):
        total = None
        for g, reg in self.regulators(disc).items():
            lf = local_factor(disc, g, inside, outside, sieve)
            if lf:
                term = ball.mul_fraction(reg, 2 * lf.numerator, lf.denominator)
                total = term if total is None else ball.add(total, term)
        return total

    # ----- continuous spectrum and cusps -----

    def mangoldt_sum(self):
        """[sum over prime powers n of 2 (Lambda(n) / n) B_m(2 log n)] for m < count."""
        if self._mangoldt is None:
            out = [ZERO] * self.count
            support = ball.from_exact(self.basis.support)
            n_limit = 2
            while ball.mul_int(ball.log(ball.from_int(n_limit)), 2)[0] < support[1]:
                n_limit *= 2
            for p in reduced_forms.primes_upto(n_limit):
                if p > n_limit:
                    break
                logp = ball.log(ball.from_int(p))
                n = p
                while n <= n_limit:
                    u = ball.mul_int(ball.log(ball.from_int(n)), 2)
                    if u[0] < support[1]:
                        coef = ball.mul_fraction(logp, 2, n)
                        for m, val in self.basis.values_at(u):
                            out[m] = ball.add(out[m], ball.mul(coef, val))
                    n *= p
            self._mangoldt = out
        return self._mangoldt

    def local_sum(self, p, sign):
        """[log p * sum_{k>=1} (-sign)^k p^(-k/2) B_m(k log p)] for m < count."""
        key = (p, sign)
        if key not in self._local_sums:
            out = [ZERO] * self.count
            support = ball.from_exact(self.basis.support)
            logp = ball.log(ball.from_int(p))
            root = ball.sqrt(ball.from_int(p))
            k = 0
            while True:
                k += 1
                u = ball.mul_int(logp, k)
                if u[0] >= support[1]:
                    break
                if k % 2 == 0:
                    size = ball.from_fraction(1, p ** (k // 2))
                else:
                    size = ball.mul_fraction(root, 1, p ** ((k + 1) // 2))
                coef = ball.mul(logp, size)
                if (-sign) ** k < 0:
                    coef = ball.neg(coef)
                for m, val in self.basis.values_at(u):
                    out[m] = ball.add(out[m], ball.mul(coef, val))
            self._local_sums[key] = out
        return self._local_sums[key]

    def parabolic_vector(self, level_primes, eps, parity, mcount, keep_constant=False):
        """Cusp, continuous spectrum and constant function terms of one level (no sieve).

        This is everything in the cuspidal trace of the class of level M = prod level_primes
        except the identity, hyperbolic and elliptic terms.
        """
        basis = self.basis
        level = product(level_primes)
        log2 = ball.log2_const()
        log_level = ball.log(ball.from_int(level)) if level > 1 else ZERO
        # L_M = log c_0 + log c_1 = log M + (1/2) log 2 for even M, log M + log 2 for odd M
        l_m = ball.add(log_level, ball.mul_fraction(log2, 1, 2) if level % 2 == 0 else log2)
        out = []
        if parity == 0:
            const = ball.mul_fraction(l_m, 1, 4)
            const = ball.sub(const, ball.mul_fraction(log2, 1, 2))
            const = ball.add(const, ball.log(ball.pi_const()))
            const = ball.sub(const, log_level)
            mang = self.mangoldt_sum()
            locals_ = [self.local_sum(p, eps[p]) for p in level_primes]
            trivial = all(eps[p] == 1 for p in level_primes)
            for m in range(mcount):
                g0 = basis.value_at_zero[m]
                val = ball.neg(ball.add(ball.mul_fraction(basis.psi_half[m], 1, 2), basis.psi_one[m]))
                if g0:
                    val = ball.add(val, ball.mul_fraction(const, g0.numerator, g0.denominator))
                val = ball.add(val, mang[m])
                for row in locals_:
                    val = ball.sub(val, row[m])
                if trivial and not keep_constant:
                    val = ball.sub(val, basis.constant[m])
                out.append(val)
        else:
            const = ball.neg(ball.add(ball.mul_fraction(l_m, 1, 4), ball.mul_fraction(log2, 1, 2)))
            for m in range(mcount):
                g0 = basis.value_at_zero[m]
                val = ball.neg(ball.mul_fraction(basis.psi_half[m], 1, 2))
                if g0:
                    val = ball.add(val, ball.mul_fraction(const, g0.numerator, g0.denominator))
                out.append(val)
        return out

    # ----- the class trace -----

    def class_vector(self, level_primes, eps, parity, mcount, cosets=None, sieve=True, keep_constant=False):
        """[S[B_m]] for m < mcount, S the trace of the class over its newforms.

        With sieve=False, S is the trace over all cusp forms of the class of the level
        (old and new).  With keep_constant=True the constant function is not removed.
        """
        level_primes = tuple(level_primes)
        if cosets is None:
            cosets = self.coset_vectors(level_primes, mcount, sieve)
        basis = self.basis
        omega = len(level_primes)
        if sieve:
            density = Fraction(product(p - 1 for p in level_primes), 24 * 2 ** omega)
        else:
            density = Fraction(product(p + 1 for p in level_primes), 24 * 2 ** omega)
        out = [ball.mul_fraction(basis.identity[m], density.numerator, density.denominator) for m in range(mcount)]
        for inside, (plus, minus, ell) in cosets.items():
            sign = product(eps[p] for p in inside)
            if sieve:
                scale = Fraction(sign, 2 ** (len(inside) + 1))
            else:
                scale = Fraction(sign * 2 ** (omega - len(inside)), 2 ** (omega + 1))
            for m in range(mcount):
                val = ball.add(plus[m], ell[m])
                val = ball.add(val, minus[m]) if parity == 0 else ball.sub(val, minus[m])
                out[m] = ball.add(out[m], ball.mul_fraction(val, scale.numerator, scale.denominator))
        divisor_levels = subsets(level_primes) if sieve else [level_primes]
        for sub in divisor_levels:
            par = self.parabolic_vector(sub, eps, parity, mcount, keep_constant)
            if sieve and (omega - len(sub)) % 2 == 1:
                for m in range(mcount):
                    out[m] = ball.sub(out[m], par[m])
            else:
                for m in range(mcount):
                    out[m] = ball.add(out[m], par[m])
        return out
