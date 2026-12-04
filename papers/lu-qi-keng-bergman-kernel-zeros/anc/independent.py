"""Check the variation integral by the residue at y=i, using Gaussian rationals.

On the slit [0,a], the upper and lower boundary values of G(y) = y sqrt(1-a/y)
are respectively +i and -i times sqrt(y(a-y)). The integral around a large
circle tends to zero. Applying the residue theorem outside the slit to
G(y)(1-y)(a-y)(1-iy)^2/(y-i)^8 therefore gives I(a) = pi times the real
part of the residue at i.
"""

from fractions import Fraction as Fr
import math


class Gq:
    """Gaussian rational re + i*im with Fraction parts."""

    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = Fr(re)
        self.im = Fr(im)

    def __add__(self, o):
        o = _g(o)
        return Gq(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return Gq(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-_g(o))

    def __rsub__(self, o):
        return _g(o) - self

    def __mul__(self, o):
        o = _g(o)
        return Gq(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def inv(self):
        n = self.re * self.re + self.im * self.im
        return Gq(self.re / n, -self.im / n)

    def __truediv__(self, o):
        return self * _g(o).inv()

    def __eq__(self, o):
        o = _g(o)
        return self.re == o.re and self.im == o.im

    def __repr__(self):
        return f"({self.re}) + ({self.im}) i"


def _g(x):
    return x if isinstance(x, Gq) else Gq(x)


I_UNIT = Gq(0, 1)


def s_mul(A, B, N):
    C = [Gq(0) for _ in range(N)]
    for i, ai in enumerate(A[:N]):
        if ai == 0:
            continue
        for j, bj in enumerate(B[: N - i]):
            C[i + j] = C[i + j] + ai * bj
    return C


def s_sqrt1p(g, N):
    """sqrt(1 + g) for a series g with g[0] = 0 (principal branch)."""
    assert g[0] == 0
    out = [Gq(0) for _ in range(N)]
    out[0] = Gq(1)
    power = [Gq(1)] + [Gq(0)] * (N - 1)
    binom = Fr(1)
    for k in range(1, N):
        binom = binom * (Fr(1, 2) - (k - 1)) / k  # binom(1/2, k)
        power = s_mul(power, g, N)
        out = [o + binom * p for o, p in zip(out, power)]
    return out


def linear_at_i(c0, c1, N):
    """Series in h of c0 + c1*y where y = i + h."""
    s = [Gq(0) for _ in range(N)]
    s[0] = _g(c0) + _g(c1) * I_UNIT
    s[1] = _g(c1)
    return s


def residue_coefficients(a):
    """Return (alpha, beta) in Q with

        Res_{y=i} [ G(y) (1-y)(a-y)(1-iy)^2 / (y-i)^8 ] = s0 * (alpha + i beta),

    where G(y) = y*sqrt(1 - a/y) (cut [0,a], G ~ y at infinity) and
    s0 = principal sqrt(1 + a i) = sqrt(1 - a/i).
    """
    a = Fr(a)
    N = 8  # need the h^7 coefficient
    # 1/(i+h) = sum_n (-1)^n h^n / i^(n+1)
    inv_series = []
    ipow = Gq(1)
    for n in range(N):
        ipow = ipow * I_UNIT  # i^(n+1)
        inv_series.append(Gq((-1) ** n) / ipow)
    f = [Gq(0) - a * c for c in inv_series]
    f[0] = f[0] + 1  # f = 1 - a/y around y = i
    f0 = f[0]
    assert f0 == Gq(1, a)
    g = [c / f0 for c in f]
    g[0] = g[0] - 1
    sq = s_sqrt1p(g, N)  # sqrt(f)/s0
    G_over_s0 = s_mul(linear_at_i(0, 1, N), sq, N)  # y * sqrt(f) / s0
    p = linear_at_i(1, -1, N)  # 1 - y
    p = s_mul(p, linear_at_i(a, -1, N), N)  # (a - y)
    one_minus_iy = [Gq(0) for _ in range(N)]
    one_minus_iy[0] = Gq(1) - I_UNIT * I_UNIT  # 1 - i*i = 2
    one_minus_iy[1] = -I_UNIT  # -i h
    p = s_mul(p, one_minus_iy, N)
    p = s_mul(p, one_minus_iy, N)
    total = s_mul(G_over_s0, p, N)
    r = total[7]
    return r.re, r.im


def sign_q_sqrtD_plus_p(q, D, p):
    """Exact sign of q*sqrt(D) + p for rationals q, p and rational D > 0."""
    sq, sp = (q > 0) - (q < 0), (p > 0) - (p < 0)
    if sq == 0:
        return sp
    if sp == 0 or sp == sq:
        return sq
    lhs, rhs = q * q * D, p * p
    if lhs == rhs:
        return 0
    return sq if lhs > rhs else sp


def re_s0_times_interval(a, alpha, beta):
    """Rational enclosure [lo, hi] of Re[s0 (alpha + i beta)], s0 = sqrt(1+ai).
    Equals ((rho+1) alpha - a beta)/(2u), rho = sqrt(1+a^2), u^2 = (rho+1)/2."""
    rho = (sqrt_lo(1 + a * a), sqrt_up(1 + a * a))
    num = sorted([(r + 1) * alpha - a * beta for r in rho])
    u = (sqrt_lo((rho[0] + 1) / 2), sqrt_up((rho[1] + 1) / 2))
    cands = [n / (2 * uu) for n in num for uu in u]
    return min(cands), max(cands)


# ---------------------------------------------------------------------------
# Certified bound at a fixed e (exact rational arithmetic, outward rounding)
# ---------------------------------------------------------------------------
#
# Notation (quadrant x >= 0, y > 0; the other quadrants follow by symmetry):
#   c = e(a-y), s = c + y = a e + (1-e) y, X^2 = c^2 + 2 c y,
#   dW = (1-r)^2 - (1-s)^2 on r = |u| < s, i.e. 0 <= x < X,
#   D(y) = int_0^X dW dx = X s - (2/3) X^3 - y^2 asinh(X/y),
#   L(y) = (4 sqrt2/3) e^{3/2} (1-y)(a-y)^{3/2} y^{1/2},   lambda = c/y.
#   kappa(t) = (1+t)/(1-t)^4 so that k = (6/pi) kappa.
# All kernel factors are written as (36/pi^2) * tilde-quantities:
#   V_e(1,-1) = (36/pi^2) * Vt,  Vt = 4 int int Re[kappa(conj u) kappa(-u)] dW.
# Proven pieces (see replay.md):
#   Vt = Vmain + E2 + E1,  Vmain = 4 int psi L dy = (16 sqrt2/3) e^{3/2} I(a),
#   |E2| <= 4[(14 sqrt3/5)(ea)^{5/2} 2 sqrt(a) + (2 sqrt3 + 4 sqrt2/3)(ea)^3],
#   |E1| <= 2 int beta2(s(y)) X^2 D dy,  beta2 = 2 kappa kappa'' + 2 kappa'^2,
#   |R| (same units) <= (6/pi) tau_t sigma_t / (1 - (6/pi) tau_t),
#   tau_t = 4 int kappa(s^2) D dy,  sigma_t = 4 int kappa(s)^2 D dy,
# with D <= (3/2)^{3/2} L, X^2 <= 3 c y for y >= y1 = ea/(1+e) (lambda <= 1)
# and D <= 2 sqrt3 c^2, X^2 <= 3 c^2, s <= 2ea for y <= y1.

PI_LO = Fr(3)
PI_HI = Fr(22, 7)
_B = 96


def sqrt_up(q, bits=_B):
    q = Fr(q)
    n = -((-q.numerator << (2 * bits)) // q.denominator)  # ceil(q * 4^bits)
    r = math.isqrt(n)
    if r * r < n:
        r += 1
    return Fr(r, 1 << bits)


def sqrt_lo(q, bits=_B):
    q = Fr(q)
    n = (q.numerator << (2 * bits)) // q.denominator
    return Fr(math.isqrt(n), 1 << bits)


def rup(q, bits=_B):
    q = Fr(q)
    return Fr(-((-q.numerator << bits) // q.denominator), 1 << bits)


def kap(t):
    return (1 + t) / (1 - t) ** 4


def kap1(t):
    return (5 + 3 * t) / (1 - t) ** 5


def kap2(t):
    return (28 + 12 * t) / (1 - t) ** 6


def beta2(t):
    return 2 * kap(t) * kap2(t) + 2 * kap1(t) ** 2


def upper_sum(a, F_inc, G_dec, N):
    """Rigorous upper bound of int_0^a F_inc*G_dec for F_inc nondecreasing,
    G_dec nonincreasing, both nonnegative."""
    h = a / N
    tot = Fr(0)
    for j in range(N):
        y0, y1 = j * h, (j + 1) * h
        tot += rup(F_inc(y1) * G_dec(y0) * h)
    return tot


def certify(a, e, N=600):
    """Return (Vmain_lo, Vmain_hi, E1, E2, Rt) as rationals, all in tilde units.
    Requires e = (rational square); e^{1/2} is taken exactly."""
    a, e = Fr(a), Fr(e)
    se = Fr(math.isqrt(e.numerator), math.isqrt(e.denominator))
    assert se * se == e, "choose e a rational square"
    e32, e52 = e * se, e * e * se
    ea = e * a
    s3, s2, sa = sqrt_up(3), sqrt_up(2), sqrt_up(a)

    def s_of(y):
        return a * e + (1 - e) * y

    def y32(y):
        return y * sqrt_up(y)

    def y12(y):
        return sqrt_up(y)

    S_E1 = upper_sum(a, lambda y: beta2(s_of(y)) * y32(y),
                     lambda y: (1 - y) * (a - y) ** 2 * sqrt_up(a - y), N)
    S_tau = upper_sum(a, lambda y: kap(s_of(y) ** 2) * y12(y),
                      lambda y: (1 - y) * (a - y) * sqrt_up(a - y), N)
    S_sig = upper_sum(a, lambda y: kap(s_of(y)) ** 2 * y12(y),
                      lambda y: (1 - y) * (a - y) * sqrt_up(a - y), N)

    E1 = 12 * s3 * e52 * S_E1 + 12 * s3 * beta2(2 * ea) * ea ** 5
    E2 = 4 * (Fr(14, 5) * s3 * e52 * a * a * sa * 2 * sa
              + (2 * s3 + 4 * s2 / 3) * ea ** 3)
    tau_t = 8 * s3 * e32 * S_tau + 8 * s3 * ea ** 3 * kap((2 * ea) ** 2)
    sig_t = 8 * s3 * e32 * S_sig + 8 * s3 * ea ** 3 * kap(2 * ea) ** 2
    tau = 6 / PI_LO * tau_t
    assert tau < 1
    Rt = 6 / PI_LO * tau_t * sig_t / (1 - tau)

    alpha, beta = residue_coefficients(a)
    lo, hi = re_s0_times_interval(a, alpha, beta)
    c_main = Fr(16, 3) * e32  # Vmain = (16 sqrt2/3) e^{3/2} * pi * Re[...]
    cands = [c_main * r2 * p * x for r2 in (sqrt_lo(2), s2)
             for p in (PI_LO, PI_HI) for x in (lo, hi)]
    return min(cands), max(cands), E1, E2, Rt


def check_normalization(nmax=40):
    """k(t) = sum t^n / c_n with c_n = int_disc |z|^{2n} (1-|z|)^2 dA
    = 2 pi * B(2n+2, 3) = 4 pi / ((2n+2)(2n+3)(2n+4)).
    Check (pi/6) * 1/c_n equals the t^n coefficient of (1+t)/(1-t)^4,
    i.e. C(n+3,3) + C(n+2,3)."""
    for n in range(nmax):
        inv_cn_over_pi = Fr((2 * n + 2) * (2 * n + 3) * (2 * n + 4), 4)
        coeff = math.comb(n + 3, 3) + math.comb(n + 2, 3)
        if inv_cn_over_pi != 6 * coeff:
            return False
    # vol(D_0) = int pi (1-|z|)^2 dA = pi^2/6, so K(0,0) = 6/pi^2 = k(0)/pi.
    return True


if __name__ == "__main__":
    assert check_normalization()
    for cutoff, expected_sign in [(Fr(3, 4), -1), (Fr(1, 4), 1)]:
        alpha, beta = residue_coefficients(cutoff)
        # For sqrt(1+ai) = u + vi, 2u Re[(u+vi)(alpha+i beta)]
        # equals alpha*sqrt(1+a^2) + alpha - a*beta, with u > 0.
        sign = sign_q_sqrtD_plus_p(alpha, 1 + cutoff**2, alpha - cutoff * beta)
        print(f"a={cutoff}, residue coefficient=({alpha}, {beta}), sign={sign}")
        assert sign == expected_sign
        if cutoff == Fr(3, 4):
            # sqrt(1+3i/4) = (3+i)/(2 sqrt(2)).
            limit = 192 * (3 * alpha - beta)
            print("Weighted kernel limit:", limit)
            assert limit == Fr(-722094183, 781250000)

    # Enclose the boundary limsup/liminf after a positive rescaling.
    for parameter in (Fr(1, 2**256), Fr(1, 10**6)):
        for cutoff, sign in [(Fr(3, 4), -1), (Fr(1, 4), 1)]:
            lower, upper, transverse, profile, resolvent = certify(cutoff, parameter)
            error = transverse + profile + resolvent
            if sign < 0:
                assert upper + error < 0
            else:
                assert lower - error > 0
            print(f"a={cutoff}, e={parameter}, certified boundary sign={sign}")
