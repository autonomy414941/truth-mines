"""Dyadic interval arithmetic and normalized Taylor coefficients.

This module uses only Python integers. Endpoints are integer multiples of 2^-192.
Represent an interval by its two outward-rounded scaled endpoints. A truncated
series stores ordinary polynomial coefficients, i.e. divided derivatives.
"""

from fractions import Fraction
from functools import lru_cache
from math import factorial, isqrt


BITS = 192
UNIT = 1 << BITS
EXP_DEG = 40
if UNIT > (8 ** (EXP_DEG + 1)) * factorial(EXP_DEG + 1):
    raise ValueError("Taylor remainder exceeds one unit")


def interval(lo, hi):
    if not isinstance(lo, int) or not isinstance(hi, int):
        raise TypeError("integer endpoints required")
    if lo > hi:
        raise ArithmeticError("reversed endpoints")
    x = object.__new__(R)
    x.lo, x.hi = lo, hi
    return x


@lru_cache(maxsize=256)
def rational(value):
    f = Fraction(value)
    p, q = f.numerator * UNIT, f.denominator
    return interval(p // q, -((-p) // q))


def expneg(p):
    """Bound exp(-p / UNIT) by range reduction followed by squaring."""
    if p < 0:
        raise ArithmeticError("expected nonpositive exponential argument")
    if p >= BITS * UNIT:
        return interval(0, 1)  # e > 2
    shifts = max(0, p.bit_length() + 3 - BITS)
    # Work on [0, 1/8]. The first omitted term is at most one unit.
    x = interval(p >> shifts, -((-p) >> shifts))
    total = ONE
    for j in range(EXP_DEG, 0, -1):
        total = ONE - x * total / j
    total = interval(total.lo - 1, total.hi + 1)
    for _ in range(shifts):
        total = total * total
    return total


class R:
    __slots__ = ("lo", "hi")

    def __new__(cls, value, radius=None):
        if isinstance(value, R):
            x = value
        elif isinstance(value, (int, str)):
            x = rational(value)
        else:
            raise TypeError("only exact inputs allowed")
        if radius is None:
            return x
        width = abs(R(radius)).hi
        return interval(x.lo - width, x.hi + width)

    def __neg__(self):
        return interval(-self.hi, -self.lo)

    def __add__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = R(other)
        return interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = R(other)
        return interval(self.lo - other.hi, self.hi - other.lo)

    def __rsub__(self, other):
        return R(other) - self

    def __mul__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        if isinstance(other, int):
            a, b = self.lo * other, self.hi * other
            return interval(min(a, b), max(a, b))
        other = R(other)
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        return interval(min(products) >> BITS, -((-max(products)) >> BITS))

    __rmul__ = __mul__

    def inverse(self):
        if self.lo <= 0 <= self.hi:
            raise ArithmeticError("denominator meets zero")
        return interval(UNIT**2 // self.hi, -((-(UNIT**2)) // self.lo))

    def __truediv__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        if isinstance(other, int) and other > 0:
            return interval(self.lo // other, -((-self.hi) // other))
        return self * R(other).inverse()

    def __rtruediv__(self, other):
        return R(other) * self.inverse()

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise TypeError("expected natural power")
        out = ONE
        for _ in range(n):
            out = out * self
        return out

    def __abs__(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return interval(0, max(-self.lo, self.hi))

    def max(self, other):
        other = R(other)
        return interval(max(self.lo, other.lo), max(self.hi, other.hi))

    def min(self, other):
        other = R(other)
        return interval(min(self.lo, other.lo), min(self.hi, other.hi))

    def union(self, other):
        return interval(min(self.lo, other.lo), max(self.hi, other.hi))

    def __lt__(self, other):
        return self.hi < R(other).lo

    def __le__(self, other):
        return self.hi <= R(other).lo

    def __gt__(self, other):
        return self.lo > R(other).hi

    def __ge__(self, other):
        return self.lo >= R(other).hi

    def upper(self):
        return interval(self.hi, self.hi)

    def lower(self):
        return interval(self.lo, self.lo)

    def mid(self):
        m = (self.lo + self.hi) // 2
        return interval(m, m)

    def abs_upper(self):
        return abs(self).upper()

    def is_finite(self):
        return True  # both endpoints are integers

    def is_exact(self):
        return self.lo == self.hi

    def sqrt(self):
        if self.lo < 0:
            raise ArithmeticError("negative square root")
        return interval(isqrt(self.lo * UNIT), isqrt(self.hi * UNIT) + 1)

    def exp(self):
        return interval(expneg(-self.lo).lo, expneg(-self.hi).hi)

    def str(self, digits=14):
        # Diagnostic output only. Both printed endpoints are rounded outward.
        scale = 10 ** digits
        a = (self.lo * scale) // UNIT
        b = -((-self.hi * scale) // UNIT)
        return f"[{a},{b}]e-{digits}"

    def __repr__(self):
        return self.str()


ZERO, ONE = R(0), R(1)


def series(coeffs):
    out = object.__new__(Jet)
    out.c = coeffs
    out.prec = len(coeffs)
    return out


class Jet:
    __slots__ = ("c", "prec")

    def __init__(self, coeffs, prec=10):
        self.c = [R(x) for x in coeffs[:prec]]
        self.c += [ZERO] * (prec - len(self.c))
        self.prec = prec

    def __getitem__(self, j):
        return self.c[j]

    def __neg__(self):
        return series([-x for x in self.c])

    def __add__(self, other):
        if not isinstance(other, Jet):
            return series([self.c[0] + other] + self.c[1:])
        return series([x + y for x, y in zip(self.c, other.c)])

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Jet):
            return series([x * other for x in self.c])
        a, b = self.c, other.c
        n = min(self.prec, other.prec)
        if n == 2:
            return series([a[0] * b[0], a[0] * b[1] + a[1] * b[0]])
        return series([sum((a[j] * b[k - j] for j in range(k + 1)), ZERO) for k in range(n)])

    __rmul__ = __mul__

    def inverse(self):
        a = self.c
        inverse = a[0].inverse()
        b = [inverse]
        for k in range(1, self.prec):
            b.append(-inverse * sum((a[j] * b[k - j] for j in range(1, k + 1)), ZERO))
        return series(b)

    def __truediv__(self, other):
        if isinstance(other, Jet):
            return self * other.inverse()
        return series([x / other for x in self.c])

    def __rtruediv__(self, other):
        return self.inverse() * other

    def exp(self):
        a = self.c
        b = [a[0].exp()]
        for k in range(1, self.prec):
            b.append(sum((j * a[j] * b[k - j] for j in range(1, k + 1)), ZERO) / k)
        return series(b)

    def sqrt(self):
        if self.prec != 2 or not self.c[0] > 0:
            raise ArithmeticError("expected a positive first-order jet")
        root = self.c[0].sqrt()
        return series([root, self.c[1] / (2 * root)])
