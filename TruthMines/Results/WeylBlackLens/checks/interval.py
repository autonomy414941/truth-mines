"""Fixed-point outward bounds used after the real branch and phases are fixed."""

from dataclasses import dataclass
from math import isqrt

from sympy import Rational

from jet import Jet

S = 10**150


@dataclass(frozen=True)
class Box:
    lo: int
    hi: int

    def __post_init__(self):
        assert self.lo <= self.hi

    @classmethod
    def hull(cls, a, b):
        u, v = Rational(a), Rational(b)
        return cls(int(u * S // 1), -int(-v * S // 1))

    def __add__(a, b):
        if isinstance(b, Jet):
            return NotImplemented
        b = box(b)
        return Box(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return Box(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if isinstance(b, Jet):
            return NotImplemented
        b = box(b)
        p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return Box(min(p) // S, -(-max(p) // S))

    __rmul__ = __mul__

    def inverse(a):
        assert a.lo * a.hi > 0, a
        return Box(S**2 // a.hi, -(-(S**2) // a.lo))

    def root(a):
        assert a.lo >= 0
        return Box(isqrt(a.lo * S), 1 + isqrt(a.hi * S))

    def __truediv__(a, b):
        if isinstance(b, Jet):
            return NotImplemented
        return a * box(b).inverse()

    def __rtruediv__(a, b):
        return a.inverse() * b

    def __pow__(a, n):
        assert isinstance(n, int) and n > 0
        return a if n == 1 else a * a ** (n - 1)

    def tight(a):
        assert a.hi - a.lo < S // 10**48, a
        return a.lo / S, a.hi / S

    def between(a, l, h):
        assert box(l).hi < a.lo <= a.hi < box(h).lo, a
        return a.tight()


def box(a):
    if isinstance(a, int):
        return Box(a * S, a * S)
    if isinstance(a, Box):
        return a
    assert isinstance(a, (int, Rational)), type(a)
    return Box.hull(a, a)


def encloses_zero(a):
    b = box(a)
    assert b.lo <= 0 <= b.hi, b
    b.tight()


def strictly_positive(a):
    assert box(a).lo > 0, a
