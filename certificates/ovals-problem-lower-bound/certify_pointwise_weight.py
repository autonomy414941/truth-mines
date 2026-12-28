#!/usr/bin/env python3
"""Exact-arithmetic certificate for the pointwise weight in the ovals problem.

A length profile is a function L(t) = mu1((0, t]) + mu2((t, pi]) on (0, pi), where mu1 and mu2 are
positive measures on (0, pi] with total mass 2*pi and int cos d(mu1 - mu2) = 0.  Every smooth strictly
convex closed curve of length 2*pi gives such a profile for every tangent direction.  Put

    W(L) = 2*pi * int_0^pi sin(t)^2 / L(t)^2 dt.

This module proves two statements with rational interval arithmetic and no floating point.

* `dual_lower_bound(t1, t2)` is a lower bound for W(L) that holds for every length profile.
* `primal_upper_bound(t1, t2)` is an upper bound for W(L) of one explicit length profile.

README.md states the mathematics.  Run the module to print the certified numbers.
"""

from fractions import Fraction
from functools import lru_cache

GRID = 10**30  # every interval endpoint is a multiple of 1/GRID
SERIES_TAIL = Fraction(1, 10**34)
STEP = Fraction(1, 4000)  # quadrature panels end on multiples of STEP
CONVEX_END = Fraction(2094, 4000)  # sin^(4/3) is convex on [0, CONVEX_END]
CONCAVE_START = Fraction(2095, 4000)  # sin^(4/3) is concave on [CONCAVE_START, pi/2]

BASE_ANGLE = Fraction(619, 5000)  # t1 of the certificate
CAP_ANGLE = Fraction(282969, 200000)  # t2 of the certificate


def _down(q):
    return Fraction((q.numerator * GRID) // q.denominator, GRID)


def _up(q):
    return Fraction(-((-q.numerator * GRID) // q.denominator), GRID)


class Interval:
    """Closed interval with rational endpoints.  Every operation rounds outward to the grid."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo = Fraction(lo)
        hi = lo if hi is None else Fraction(hi)
        if lo > hi:
            raise ValueError("empty interval")
        self.lo = _down(lo)
        self.hi = _up(hi)

    @staticmethod
    def _coerce(value):
        return value if isinstance(value, Interval) else Interval(value)

    def __add__(self, other):
        other = Interval._coerce(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-Interval._coerce(other))

    def __rsub__(self, other):
        return Interval._coerce(other) - self

    def __mul__(self, other):
        other = Interval._coerce(other)
        products = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = Interval._coerce(other)
        if other.lo <= 0:
            raise ZeroDivisionError("divisor interval is not positive")
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __pow__(self, exponent):
        if not isinstance(exponent, int) or exponent < 0:
            raise ValueError("exponent must be a nonnegative integer")
        result = Interval(1)
        for _ in range(exponent):
            result = result * self
        return result


def _alternating_series(first_term, ratio_of_next, first_decreasing_index):
    """Enclose sum_k (-1)^k a_k with a_0 = first_term and a_{k+1} = a_k * ratio_of_next(k).

    The terms a_k decrease for k >= first_decreasing_index, so the remainder after the term of
    index k >= first_decreasing_index lies between 0 and the next term.
    """
    total = term = first_term
    k = 0
    while True:
        following = term * ratio_of_next(k)
        if k >= first_decreasing_index and following < SERIES_TAIL:
            break
        k += 1
        term = following
        total += term if k % 2 == 0 else -term
    if k % 2 == 0:
        return Interval(total - following, total)
    return Interval(total, total + following)


@lru_cache(maxsize=None)
def sin_enclosure(x):
    """Interval that contains sin(x) for a rational 0 <= x <= 3."""
    x = Fraction(x)
    if not 0 <= x <= 3:
        raise ValueError("argument outside [0, 3]")
    square = x * x  # square <= 9 < 4 * 5, so the terms decrease from index 1 on
    return _alternating_series(x, lambda k: square / ((2 * k + 2) * (2 * k + 3)), 1)


@lru_cache(maxsize=None)
def cos_enclosure(x):
    """Interval that contains cos(x) for a rational 0 <= x <= 3."""
    x = Fraction(x)
    if not 0 <= x <= 3:
        raise ValueError("argument outside [0, 3]")
    square = x * x  # square <= 9 < 3 * 4, so the terms decrease from index 1 on
    return _alternating_series(Fraction(1), lambda k: square / ((2 * k + 1) * (2 * k + 2)), 1)


def _arctan_reciprocal(n):
    """Interval that contains arctan(1/n) = sum_k (-1)^k / ((2k+1) n^(2k+1)) for an integer n >= 2."""
    square = Fraction(1, n * n)
    return _alternating_series(
        Fraction(1, n), lambda k: square * Fraction(2 * k + 1, 2 * k + 3), 0
    )


@lru_cache(maxsize=None)
def pi_enclosure():
    """Interval that contains pi, from Machin's formula pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    return 16 * _arctan_reciprocal(5) - 4 * _arctan_reciprocal(239)


def _floor_cube_root(n):
    if n < 0:
        raise ValueError("negative argument")
    if n == 0:
        return 0
    root = 1 << ((n.bit_length() + 2) // 3)
    while True:
        smaller = (2 * root + n // (root * root)) // 3
        if smaller >= root:
            break
        root = smaller
    if not root**3 <= n < (root + 1) ** 3:
        raise ArithmeticError("cube root iteration failed")
    return root


def cube_root(interval):
    """Interval that contains the cube roots of a nonnegative interval."""
    if interval.lo < 0:
        raise ValueError("negative argument")
    lo = _floor_cube_root(interval.lo.numerator * GRID**3 // interval.lo.denominator)
    hi = _floor_cube_root(-((-interval.hi.numerator * GRID**3) // interval.hi.denominator)) + 1
    return Interval(Fraction(lo, GRID), Fraction(hi, GRID))


@lru_cache(maxsize=None)
def sin_four_thirds(x):
    """Interval that contains sin(x)^(4/3) for a rational 0 <= x <= 3."""
    return cube_root(sin_enclosure(x)) ** 4


def _check_curvature_breakpoints():
    """sin^(4/3) has second derivative (4/9) sin^(-2/3) (cos^2 - 3 sin^2), and tan increases."""
    s, c = sin_enclosure(CONVEX_END), cos_enclosure(CONVEX_END)
    if not 3 * s.hi**2 <= c.lo**2:
        raise ArithmeticError("CONVEX_END is not below pi/6")
    s, c = sin_enclosure(CONCAVE_START), cos_enclosure(CONCAVE_START)
    if not 3 * s.lo**2 >= c.hi**2:
        raise ArithmeticError("CONCAVE_START is not above pi/6")


def integral_sin_four_thirds(a, b):
    """Interval that contains int_a^b sin(t)^(4/3) dt for rationals 0 <= a <= b <= 157/100."""
    a, b = Fraction(a), Fraction(b)
    if not 0 <= a <= b <= Fraction(157, 100):
        raise ValueError("need 0 <= a <= b <= 1.57")
    _check_curvature_breakpoints()
    nodes = [a]
    index = a // STEP + 1
    while index * STEP < b:
        nodes.append(index * STEP)
        index += 1
    nodes.append(b)
    total = Interval(0)
    for left, right in zip(nodes, nodes[1:]):
        width = right - left
        if width == 0:
            continue
        f_left, f_right = sin_four_thirds(left), sin_four_thirds(right)
        if right <= CONVEX_END:  # midpoint rule <= integral <= trapezoid rule
            f_mid = sin_four_thirds((left + right) / 2)
            panel = Interval(f_mid.lo * width, (f_left.hi + f_right.hi) / 2 * width)
        elif left >= CONCAVE_START:  # trapezoid rule <= integral <= midpoint rule
            f_mid = sin_four_thirds((left + right) / 2)
            panel = Interval((f_left.lo + f_right.lo) / 2 * width, f_mid.hi * width)
        else:  # the integrand increases on [0, pi/2]
            panel = Interval(f_left.lo * width, f_right.hi * width)
        total = total + panel
    return total


def integral_sin_squared(v):
    """Interval that contains int_0^v sin(t)^2 dt = v/2 - sin(2v)/4 for a rational 0 <= v <= 3/2."""
    v = Fraction(v)
    return Interval(v / 2) - sin_enclosure(2 * v) / 4


def _check_angles(t1, t2):
    t1, t2 = Fraction(t1), Fraction(t2)
    if not Fraction(1, 1000) <= t1 < t2 <= Fraction(3, 2):
        raise ValueError("need 1/1000 <= t1 < t2 <= 3/2")
    return t1, t2


def certificate_parts(t1, t2):
    """Intervals for K(t1, t2) and m(t1, t2) of the dual certificate."""
    t1, t2 = _check_angles(t1, t2)
    quarter_pi = pi_enclosure() / 4
    base = integral_sin_squared(t1)  # int_0^t1 sin^2
    cap = quarter_pi - integral_sin_squared(t2)  # int_t2^(pi/2) sin^2
    sin1, sin2 = sin_enclosure(t1), sin_enclosure(t2)
    k = base / cube_root(sin1) ** 2 + integral_sin_four_thirds(t1, t2) + cap / cube_root(sin2) ** 2
    m = base / sin1 + cos_enclosure(t1) + 2 * (cap / sin2 - cos_enclosure(t2))
    return k, m


def dual_lower_bound(t1=BASE_ANGLE, t2=CAP_ANGLE):
    """Rational c such that W(L) >= c for every admissible length profile L via the piecewise dual inequality in README.md."""
    k, m = certificate_parts(t1, t2)
    band = max(Fraction(1), m.hi)
    return _down(4 * k.lo**3 / (pi_enclosure().hi * band**2))


def primal_upper_bound(t1=BASE_ANGLE, t2=CAP_ANGLE):
    """Rational c such that W(L) <= c for the explicit piecewise length profile documented in README.md.

    With r = sin(t1)^(1/3), the profile is C*r on (0, t1], C*sin(t)^(1/3) on (t1, t2) and 2*C*r on
    [t2, pi/2], continued by L(pi - t) = L(t) up to the value at pi - t2.  It is a length profile when
    sin(t2) <= 8 sin(t1) and C*r <= pi; the function asks for C*r <= 2 pi / 3.
    """
    t1, t2 = _check_angles(t1, t2)
    if not sin_enclosure(t2).hi <= 8 * sin_enclosure(t1).lo:
        raise ValueError("profile is not monotone: sin(t2) > 8 sin(t1)")
    pi = pi_enclosure()
    r = cube_root(sin_enclosure(t1))
    middle = integral_sin_four_thirds(t1, t2)
    base = integral_sin_squared(t1)
    cap = pi / 4 - integral_sin_squared(t2)
    closure = r * (1 - cos_enclosure(t1)) + middle + 2 * r * cos_enclosure(t2)  # equals pi / C
    if not 3 * r.hi <= 2 * closure.lo:  # C*r <= 2 pi / 3; then l >= C*r on the whole circle
        raise ValueError("profile has C*r > 2 pi / 3")
    energy = base / r**2 + middle + cap / (4 * r**2)
    return _up((4 * energy * closure**2 / pi).hi)


def hoelder_constant():
    """Interval that contains (int_0^pi sin^(4/3))^3 / (2 pi), the constant of the Hoelder estimate."""
    pi = pi_enclosure()
    start, end = STEP, Fraction(157, 100)
    # 0 <= sin(t) <= t on [0, start], and sin(end) <= sin(t) <= 1 on [end, pi/2]
    head = Interval(0, Fraction(3, 7) * cube_root(Interval(start)).hi ** 7)
    gap = pi / 2 - end
    tail = Interval(sin_four_thirds(end).lo * gap.lo, gap.hi)
    half = head + integral_sin_four_thirds(start, end) + tail
    return (2 * half) ** 3 / (2 * pi)


def decimal(q, digits, upward):
    """Decimal string of the rational q with the last digit rounded up or down as requested."""
    scaled = Fraction(q) * 10**digits
    n = -((-scaled.numerator) // scaled.denominator) if upward else scaled.numerator // scaled.denominator
    sign = "-" if n < 0 else ""
    return f"{sign}{abs(n) // 10**digits}.{abs(n) % 10**digits:0{digits}d}"


def main():
    lower = dual_lower_bound()
    upper = primal_upper_bound()
    hoelder = hoelder_constant()
    _, m = certificate_parts(BASE_ANGLE, CAP_ANGLE)
    print(f"certificate angles: t1 = {BASE_ANGLE}, t2 = {CAP_ANGLE}")
    print(f"m(t1, t2) lies in [{decimal(m.lo, 12, False)}, {decimal(m.hi, 12, True)}]")
    print(f"every length profile:   W >= {decimal(lower, 10, False)}")
    print(f"one length profile has: W <= {decimal(upper, 10, True)}")
    print(f"Hoelder constant lies in [{decimal(hoelder.lo, 10, False)}, {decimal(hoelder.hi, 10, True)}]")
    if not (lower > hoelder.hi and upper >= lower):
        raise SystemExit("certificate does not improve the Hoelder constant")
    print(f"gain over the Hoelder constant: at least {decimal(lower - hoelder.hi, 10, False)}")


if __name__ == "__main__":
    main()
