"""Exact-arithmetic witnesses for a ball / parabolic-domain argument.

All arithmetic is over the Gaussian rationals Q(i) built on fractions.Fraction,
so every comparison is an exact identity on explicit finite witnesses.  There
are no assert statements: a failed check raises VerificationError, so the
script behaves the same under ``python -E -B -O``.

Notation (V ranges over C^2):
    rho_t(X, V) = 2 Re X - t |X|^2 - ||V||^2,        D_t = {rho_t > 0}.
    t = 1 is the unit ball centred at (1, 0); t = 0 is the parabolic (Siegel)
    domain.  X has weight 1 and V has weight 1/2: with s = sqrt(t) the monomial
    X^a V^beta picks up s^(2a + |beta|) under (X, V) -> (s^2 X, s V).
"""


import sys
from fractions import Fraction as F
from math import comb, factorial, isqrt


class VerificationError(Exception):
    """Raised when an exact check fails."""


_CHECK_COUNT = [0]


def require(condition, message):
    """Count one check and raise VerificationError unless it holds."""
    _CHECK_COUNT[0] += 1
    if not condition:
        raise VerificationError(message)


def sign(q):
    return (q > 0) - (q < 0)


def rational_sqrt(q):
    """Nonnegative rational square root of q, or None if q is not a rational square."""
    q = F(q)
    if q < 0:
        return None
    num, den = isqrt(q.numerator), isqrt(q.denominator)
    if num * num == q.numerator and den * den == q.denominator:
        return F(num, den)
    return None


class GQ:
    """Exact complex number re + i*im with Fraction parts."""

    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        if isinstance(re, float) or isinstance(im, float):
            raise TypeError("floats are not allowed in exact arithmetic")
        self.re = F(re)
        self.im = F(im)

    @staticmethod
    def lift(value):
        if isinstance(value, GQ):
            return value
        if isinstance(value, (int, F)):
            return GQ(value)
        raise TypeError(f"cannot treat {type(value).__name__} as a Gaussian rational")

    def __add__(self, other):
        o = GQ.lift(other)
        return GQ(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return GQ(-self.re, -self.im)

    def __sub__(self, other):
        o = GQ.lift(other)
        return GQ(self.re - o.re, self.im - o.im)

    def __rsub__(self, other):
        return GQ.lift(other) - self

    def __mul__(self, other):
        o = GQ.lift(other)
        return GQ(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def norm(self):
        """|z|^2 as an exact Fraction."""
        return self.re * self.re + self.im * self.im

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def inverse(self):
        n = self.norm()
        if n == 0:
            raise VerificationError("division by zero in Q(i)")
        return GQ(self.re / n, -self.im / n)

    def __truediv__(self, other):
        return self * GQ.lift(other).inverse()

    def __rtruediv__(self, other):
        return GQ.lift(other) * self.inverse()

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("only nonnegative integer powers are supported")
        result, base = GQ(1), self
        while n:
            if n & 1:
                result = result * base
            base = base * base
            n >>= 1
        return result

    def __eq__(self, other):
        if not isinstance(other, (GQ, int, F)):
            return NotImplemented
        o = GQ.lift(other)
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))

    def __repr__(self):
        return f"({self.re}{'+' if self.im >= 0 else '-'}{abs(self.im)}i)"


def gq(re, im=0):
    """Gaussian rational from ints or strings such as "-1/3"."""
    return GQ(F(re), F(im))


I = GQ(0, 1)


ZERO_V = (GQ(0), GQ(0))


def vnorm(V):
    """||V||^2."""
    return sum((v.norm() for v in V), F(0))


def rho(t, X, V):
    """rho_t(X, V) = 2 Re X - t |X|^2 - ||V||^2."""
    return 2 * X.re - F(t) * X.norm() - vnorm(V)


def same_point(p, q):
    (X, V), (Y, U) = p, q
    return X == Y and len(V) == len(U) and all(a == b for a, b in zip(V, U))


def scale_to_ball(t, r, X, V):
    """(X, V) -> (t X, r V) with r^2 = t; rho_1 of the image equals t * rho_t."""
    return F(t) * X, tuple(r * v for v in V)


def scale_from_ball(t, r, Y, U):
    return Y / F(t), tuple(u / r for u in U)


def cayley(t, X, V):
    """C_t(X, V) = (X, V) / (1 - t X / 2); rho_0 o C_t = rho_t / |1 - t X / 2|^2."""
    den = 1 - F(t) * X / 2
    if den.is_zero():
        raise VerificationError("evaluated the Cayley map at its pole")
    return X / den, tuple(v / den for v in V)


def cayley_inverse(t, Y, U):
    den = 1 + F(t) * Y / 2
    if den.is_zero():
        raise VerificationError("evaluated the inverse Cayley map at its pole")
    return Y / den, tuple(u / den for u in U)


def ball_dilation(R, r, X, V):
    """F_R(X, V) = (2 R X, 2 r V) / (2 + (R - 1) X), where r^2 = R > 0.

    F_R = C_1^{-1} o (Y, U -> R Y, r U) o C_1 is a fractional-linear automorphism
    of the ball D_1 fixing the boundary points X = 0 and X = 2; F_{1/R} inverts it.
    """
    R, r = F(R), F(r)
    den = 2 + (R - 1) * X
    if den.is_zero():
        raise VerificationError("evaluated F_R at its pole")
    return 2 * R * X / den, tuple(2 * r * v / den for v in V)


def centred_ball_map(c, s, z, w):
    """phi(z, w) = ((z + c) / (1 + c z), s w / (1 + c z)) on |z|^2 + ||w||^2 < 1."""
    den = 1 + c * z
    if den.is_zero():
        raise VerificationError("evaluated the centred ball map at its pole")
    return (z + c) / den, tuple(s * v / den for v in w)


def phase(lam, X, V):
    """Complex phase symmetry (X, V) -> (X, lam V) with |lam| = 1."""
    return X, tuple(lam * v for v in V)


POINTS = [
    (+1, gq(1), ZERO_V),                                   # centre of D_1
    (+1, gq("1/2", "1/3"), (gq("1/4"), gq(0, "-1/5"))),
    (+1, gq("3/2", "-1/4"), (gq("1/3", "1/3"), gq("-1/6"))),
    (+1, gq("2/5"), (gq("3/4"), gq(0))),                   # close to the boundary
    (0, gq(0), ZERO_V),                                    # boundary point fixed by F_R
    (0, gq(2), ZERO_V),                                    # its antipode
    (0, gq("2/5"), (gq("4/5"), gq(0))),
    (0, gq(1, "-3/5"), (gq(0), gq(0, "4/5"))),
    (-1, gq("1/10", "2/5"), (gq("1/7"), gq("1/9", "1/8"))),
    (-1, gq(3), (gq(1), I)),
    (-1, gq("-1/3", "1/2"), (gq("1/2"), gq("1/2"))),
]


T_VALUES = [F(0), F(1, 4), F(1), F(4), F(9, 4)]


SQUARE_SCALES = [F(4), F(9, 4), F(1, 9), F(25, 16)]


DIM_V = 2


def multi_indices(n, total):
    """All alpha in N^n with |alpha| = total."""
    if n == 1:
        return [(total,)]
    return [(first,) + rest
            for first in range(total, -1, -1)
            for rest in multi_indices(n - 1, total - first)]


def weighted_polynomial(k):
    """P_k = sum_{m=0}^{k} sum_{|alpha|=2m} c_{m,alpha} X^(k-m) V^alpha, all c nonzero."""
    poly, index = {}, 0
    for m in range(k + 1):
        for alpha in multi_indices(DIM_V, 2 * m):
            index += 1
            poly[(k - m,) + alpha] = GQ(F(index, m + 1), F((-1) ** index * (index % 3 + 1), 7))
    return poly


def poly_eval(poly, X, V):
    total = GQ(0)
    for exponent, coeff in poly.items():
        term = coeff * X ** exponent[0]
        for v, b in zip(V, exponent[1:]):
            term = term * v ** b
        total = total + term
    return total


def add_poly(*polys):
    out = {}
    for poly in polys:
        for exponent, coeff in poly.items():
            out[exponent] = out.get(exponent, GQ(0)) + coeff
    return {e: c for e, c in out.items() if not c.is_zero()}


def forward_difference(poly, order, X, V, h):
    """(Delta_h^order P)(X, V) = sum_j (-1)^(order-j) C(order, j) P(X + j h, V)."""
    total = GQ(0)
    for j in range(order + 1):
        total = total + (-1) ** (order - j) * comb(order, j) * poly_eval(poly, X + j * h, V)
    return total


def gate(a, x):
    """(h, u) = (1 / (1 + a x), 1 - h) for a rational a > 0."""
    a = F(a)
    if a <= 0:
        raise VerificationError("gate weight a must be positive")
    den = 1 + a * x
    if den.is_zero():
        raise VerificationError("gate pole: 1 + a x = 0")
    h = 1 / den
    return h, 1 - h


def chain_energy(gates):
    """Exact bookkeeping for q_j = u_j^2 prod_{i<j} h_i^2.

    Returns (masses, tail, dissipation): masses[j] = |q_j|, tail = prod |h_i|^2,
    dissipation = sum_j gap_j prod_{i<j} |h_i|^2 with gap = 1 - |h|^2 - |u|^2.
    """
    masses, dissipation = [], F(0)
    carried, carried_sq, weight = GQ(1), GQ(1), F(1)
    for a, x in gates:
        a = F(a)
        h, u = gate(a, x)
        w = u * carried
        q = u * u * carried_sq
        require(q == w * w, "q_j = (u_j prod_{i<j} h_i)^2")
        mass = w.norm()
        require(q.norm() == mass * mass, "|q_j| = |u_j prod h_i|^2 exactly")
        z = a * x
        gap = 1 - h.norm() - u.norm()
        require(gap == 2 * z.re / (1 + z).norm(), "1 - |h|^2 - |u|^2 = 2 Re(a x) / |1 + a x|^2")
        next_weight = weight * h.norm()
        require(mass == weight - next_weight - gap * weight,
                "telescoping step |q_j| = W_j - W_{j+1} - gap_j W_j")
        masses.append(mass)
        dissipation += gap * weight
        carried = carried * h
        carried_sq = carried_sq * h * h
        weight = next_weight
        require(weight == carried.norm(), "W_{j+1} = |prod_{i<=j} h_i|^2")
    require(sum(masses, F(0)) + weight + dissipation == 1,
            "energy identity: sum |q_j| + prod |h_i|^2 + dissipation = 1")
    return masses, weight, dissipation


def section_domains():
    for expected, X, V in POINTS:
        r1 = rho(1, X, V)
        require(sign(r1) == expected, f"witness {X}, {V} sits on the wrong side of D_1")
        require(r1 == 1 - (1 - X).norm() - vnorm(V), "D_1 is the unit ball centred at (1, 0)")
        for t in T_VALUES:
            require(rho(0, X, V) - rho(t, X, V) == t * X.norm(),
                    "rho_0 - rho_t = t |X|^2, so D_t lies inside D_0")
            den = 1 - t * X / 2
            if den.is_zero():
                continue
            Y, U = cayley(t, X, V)
            require(rho(0, Y, U) == rho(t, X, V) / den.norm(), "C_t carries rho_t to rho_0")
            require(same_point(cayley_inverse(t, Y, U), (X, V)), "C_t^{-1} o C_t = id")
    for t in SQUARE_SCALES:
        r = rational_sqrt(t)
        require(r is not None and r * r == t, f"{t} is a rational square")
        for _, X, V in POINTS:
            for root in (r, -r):
                Y, U = scale_to_ball(t, root, X, V)
                require(rho(1, Y, U) == t * rho(t, X, V), "(t X, +-sqrt(t) V) carries D_t onto D_1")
                require(same_point(scale_from_ball(t, root, Y, U), (X, V)), "inverse scaling")
    require(rational_sqrt(F(2)) is None and rational_sqrt(F(8, 9)) is None,
            "2 and 8/9 are not rational squares")


def section_forward_difference():
    steps = [gq(1), gq("1/3", "-1/2"), gq(0, 2)]
    for k in range(4):
        P = weighted_polynomial(k)
        lead = P[(k, 0, 0)]
        control = add_poly(P, {(k + 1, 0, 0): gq(1)})
        for _, X, V in POINTS:
            for h in steps:
                require(forward_difference(P, k + 1, X, V, h) == 0,
                        f"Delta^{k + 1} in X annihilates P_{k}")
                require(forward_difference(P, k, X, V, h) == factorial(k) * h ** k * lead,
                        f"Delta^{k} P_{k} = {k}! h^{k} c_X^{k} (order k + 1 is sharp)")
                bad = forward_difference(control, k + 1, X, V, h)
                require(bad == factorial(k + 1) * h ** (k + 1) and not bad.is_zero(),
                        f"control: Delta^{k + 1} (P_{k} + X^{k + 1}) = {k + 1}! h^{k + 1} != 0")


A_VALUES = [F(1, 2), F(1), F(3)]


RE_ADMISSIBLE = [F(0), F(1, 3), F(1), F(2)]


RE_FORBIDDEN = [F(-1, 4), F(-3, 5)]


IM_VALUES = [F(-2), F(-1, 2), F(0), F(1), F(3)]


def section_gates():
    admissible = []
    for a in A_VALUES:
        for re in RE_ADMISSIBLE + RE_FORBIDDEN:
            for im in IM_VALUES:
                x = GQ(re, im)
                h, u = gate(a, x)
                z = a * x
                require(u == z / (1 + z), "u = 1 - h = a x / (1 + a x)")
                gap = 1 - h.norm() - u.norm()
                require(sign(gap) == sign(re), "gate gap is positive / zero / negative with Re x")
                if re >= 0:
                    admissible.append((a, x))
    count = len(admissible)
    lossless_seen = lossy_seen = 0
    for c in range(40):
        chain = [admissible[(7 * c + 11 * j) % count] for j in range(1 + c % 5)]
        masses, tail, dissipation = chain_energy(chain)
        total = sum(masses, F(0))
        lossy = any(x.re > 0 for _, x in chain)
        require(total <= 1, "sum |q_j| <= 1 when every Re x_j >= 0")
        require(tail > 0, "tail prod |h_i|^2 is positive")
        require(dissipation >= 0 and (dissipation > 0) == lossy,
                "dissipation is strictly positive exactly when some Re x_j > 0")
        if lossy:
            require(total < 1 - tail, "strict gap beyond the tail when some Re x_j > 0")
            lossy_seen += 1
        else:
            require(total + tail == 1, "no loss when every Re x_j = 0")
            lossless_seen += 1
    require(lossless_seen > 0 and lossy_seen > 0, "the chain family covers both regimes")
    masses, tail, dissipation = chain_energy([(1, I), (2, gq(0, "-3/2")), (F(1, 2), gq(0)), (3, gq(0, 5))])
    require(dissipation == 0 and sum(masses, F(0)) + tail == 1, "purely imaginary chain conserves energy")
    # Failure with Re x < 0: the identity still holds, but the gap turns negative.
    bad = gq("-1/3", "1/3")
    masses, tail, dissipation = chain_energy([(1, bad), (1, bad)])
    require(masses == [F(2, 5), F(18, 25)], "Re x < 0 witness: |q_1| = 2/5, |q_2| = 18/25")
    require(sum(masses, F(0)) == F(28, 25), "Re x < 0 witness: sum |q_j| = 28/25")
    require(sum(masses, F(0)) > 1 and dissipation < 0, "with Re x < 0 the bound sum |q_j| <= 1 fails")
    masses, _, _ = chain_energy([(1, gq("-2/3"))])
    require(masses == [F(4)], "single gate at x = -2/3 gives |q_1| = 4 > 1")


def section_ball_automorphism():
    for R in SQUARE_SCALES:
        r = rational_sqrt(R)
        require(r is not None, f"scale {R} is a rational square")
        c, s = (1 - R) / (1 + R), 2 * r / (1 + R)
        require(s * s == 1 - c * c, "s = sqrt(1 - c^2) is rational because R is a square")
        for fixed in ((gq(0), ZERO_V), (gq(2), ZERO_V)):
            require(same_point(ball_dilation(R, r, *fixed), fixed), "F_R fixes X = 0 and X = 2")
        for expected, X, V in POINTS:
            image = ball_dilation(R, r, X, V)
            den = 2 + (R - 1) * X
            require(rho(1, *image) == 4 * R * rho(1, X, V) / den.norm(),
                    "rho_1 o F_R = 4 R rho_1 / |2 + (R - 1) X|^2")
            require(sign(rho(1, *image)) == expected, "F_R preserves interior, boundary and exterior")
            require(same_point(ball_dilation(1 / R, 1 / r, *image), (X, V)), "F_{1/R} o F_R = id")
            require(same_point(ball_dilation(R, r, *ball_dilation(1 / R, 1 / r, X, V)), (X, V)),
                    "F_R o F_{1/R} = id")
            require(same_point(ball_dilation(R, -r, X, V), phase(gq(-1), *image)),
                    "the root -r gives F_R followed by V -> -V")
            if not (1 - X / 2).is_zero():
                Y, U = cayley(1, X, V)
                via_siegel = cayley_inverse(1, R * Y, tuple(r * u for u in U))
                require(same_point(via_siegel, image), "F_R = C_1^{-1} o (R Y, r U) o C_1")
            z = 1 - X
            zc, wc = centred_ball_map(c, s, z, V)
            require(same_point((1 - zc, wc), image),
                    "in z = 1 - X, F_R is the standard ball automorphism along e_1")
            require(1 - zc.norm() - vnorm(wc)
                    == (1 - c * c) * (1 - z.norm() - vnorm(V)) / (1 + c * z).norm(),
                    "1 - |phi|^2 = (1 - c^2)(1 - |z|^2 - ||w||^2) / |1 + c z|^2")
    X, V = gq("2/5"), (gq("3/4"), gq(0))
    wrong = ball_dilation(4, 4, X, V)
    require(rho(1, X, V) > 0 and rho(1, *wrong) < 0,
            "control: scaling V by R instead of sqrt(R) pushes an interior point out of D_1")
    c2 = (1 - F(2)) / (1 + F(2))
    require(rational_sqrt(F(2)) is None and rational_sqrt(1 - c2 * c2) is None,
            "control: for R = 2 the coefficient sqrt(1 - c^2) = sqrt(8/9) is irrational")


SECTIONS = [
    ("Cayley coordinates and scaled domains", section_domains),
    ("normal forward differences", section_forward_difference),
    ("holomorphic weights and energy telescoping", section_gates),
    ("ball automorphisms", section_ball_automorphism),
]


def main():
    try:
        for title, run in SECTIONS:
            before = _CHECK_COUNT[0]
            run()
            print(f"ok   {title} ({_CHECK_COUNT[0] - before} checks)")
    except VerificationError as exc:
        print(f"FAIL {exc} (after {_CHECK_COUNT[0]} checks)", file=sys.stderr)
        return 1
    print(f"all {_CHECK_COUNT[0]} exact checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
