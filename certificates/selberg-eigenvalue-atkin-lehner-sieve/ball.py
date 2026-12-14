"""Rigorous interval arithmetic with integer endpoints.

A ball is a pair (lo, hi) of Python integers and stands for the real interval
[lo / 2**PREC, hi / 2**PREC].  Every operation returns a ball that contains
the exact result for every choice of real numbers in the input balls: lower
endpoints are rounded down and upper endpoints are rounded up, with integer
arithmetic only.
"""
from math import isqrt

PREC = 160
ONE = 1 << PREC


def from_int(n):
    return (n << PREC, n << PREC)


def from_fraction(num, den):
    """Ball containing num/den for integers num and den > 0."""
    if den <= 0:
        raise ValueError("denominator must be positive")
    return ((num << PREC) // den, -((-(num << PREC)) // den))


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def neg(a):
    return (-a[1], -a[0])


def mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p) >> PREC, -((-max(p)) >> PREC))


def mul_int(a, n):
    return (a[0] * n, a[1] * n) if n >= 0 else (a[1] * n, a[0] * n)


def mul_fraction(a, num, den):
    """a * num/den for integers num and den > 0."""
    if den <= 0:
        raise ValueError("denominator must be positive")
    lo, hi = (a[0] * num, a[1] * num) if num >= 0 else (a[1] * num, a[0] * num)
    return (lo // den, -((-hi) // den))


def inv(a):
    if a[0] <= 0 <= a[1]:
        raise ZeroDivisionError("ball contains zero")
    num = 1 << (2 * PREC)
    return (num // a[1], -((-num) // a[0]))


def div(a, b):
    return mul(a, inv(b))


def sqrt(a):
    if a[0] < 0:
        raise ValueError("square root of a ball that reaches below zero")
    lo = isqrt(a[0] << PREC)
    hi = isqrt(a[1] << PREC)
    if hi * hi != (a[1] << PREC):
        hi += 1
    return (lo, hi)


def hull(a, b):
    return (min(a[0], b[0]), max(a[1], b[1]))


def widen(a, err):
    """a enlarged by the nonnegative integer err (in units of 2**-PREC)."""
    return (a[0] - err, a[1] + err)


def is_positive(a):
    return a[0] > 0


def lower_fraction(a):
    """The lower endpoint as an exact Fraction."""
    from fractions import Fraction
    return Fraction(a[0], ONE)


def upper_fraction(a):
    """The upper endpoint as an exact Fraction."""
    from fractions import Fraction
    return Fraction(a[1], ONE)


def from_exact(x):
    """Ball containing the Fraction or integer x."""
    from fractions import Fraction
    x = Fraction(x)
    return from_fraction(x.numerator, x.denominator)


def floor_int(a):
    """Floor of the lower endpoint."""
    return a[0] >> PREC


def mid_float(a):
    return (a[0] + a[1]) / (2 * ONE)


def _atanh_small(z):
    """Ball for atanh(z), z a ball inside [0, 1/2]."""
    if z[0] < 0 or z[1] > ONE // 2:
        raise ValueError("argument outside [0, 1/2]")
    z2 = mul(z, z)
    term = z
    total = z
    j = 1
    while term[1] > 0 and j < 400:
        term = mul(term, z2)
        j += 2
        total = add(total, (term[0] // j, -((-term[1]) // j)))
        if term[1] < 4:
            break
    # remainder: sum_{i>j} z^i/i <= z^(j+2) / ((j+2)(1-z^2)) <= term*z2*(4/3)/(j+2)
    rem = mul(term, z2)[1] * 4 // 3 // (j + 2) + 2
    return (total[0], total[1] + rem)


_LOG2 = None


def log2_const():
    global _LOG2
    if _LOG2 is None:
        _LOG2 = mul_int(_atanh_small(from_fraction(1, 3)), 2)
    return _LOG2


def _log_point(n, upper):
    """Lower (upper=False) or upper bound, as an integer, of log(n / 2**PREC)."""
    if n <= 0:
        raise ValueError("logarithm of a nonpositive number")
    e = n.bit_length() - 1 - PREC
    if e >= 0:
        m = (n >> e, -((-n) >> e))
    else:
        m = (n << -e, n << -e)
    z = div(sub(m, from_int(1)), add(m, from_int(1)))
    z = (max(z[0], 0), z[1])
    res = add(mul_int(log2_const(), e), mul_int(_atanh_small(z), 2))
    return res[1] if upper else res[0]


def log(a):
    if a[0] <= 0:
        raise ValueError("logarithm of a ball that reaches zero")
    return (_log_point(a[0], False), _log_point(a[1], True))


def _exp_point(n):
    """Ball for exp(n / 2**PREC)."""
    shift = max(0, n.bit_length() - PREC + 8)
    r = (n >> shift, -((-n) >> shift))
    term = from_int(1)
    total = from_int(1)
    j = 0
    while j < 200:
        j += 1
        term = mul(term, r)
        term = (term[0] // j, -((-term[1]) // j))
        total = add(total, term)
        if max(abs(term[0]), abs(term[1])) < 4:
            break
    # |r| <= 2**-8, so the tail is at most twice the last term in size
    total = widen(total, 2 * max(abs(term[0]), abs(term[1])) + 4)
    for _ in range(shift):
        total = mul(total, total)
    return total


def exp(a):
    lo = _exp_point(a[0])
    hi = _exp_point(a[1])
    return (lo[0], hi[1])


def _atan_inverse_int(q):
    """Ball for atan(1/q), q an integer >= 2 (alternating series)."""
    x = from_fraction(1, q)
    x2 = mul(x, x)
    term = x
    total = x
    j = 1
    sign = 1
    while term[1] > 2:
        term = mul(term, x2)
        j += 2
        sign = -sign
        piece = (term[0] // j, -((-term[1]) // j))
        total = add(total, piece) if sign > 0 else sub(total, piece)
    return widen(total, term[1] // j + 2)


_PI = None


def pi_const():
    global _PI
    if _PI is None:
        _PI = sub(mul_int(_atan_inverse_int(5), 16), mul_int(_atan_inverse_int(239), 4))
    return _PI


def bernoulli_numbers(count):
    """Exact Bernoulli numbers B_0 .. B_(count-1) as (num, den) pairs (B_1 = -1/2)."""
    from fractions import Fraction
    from math import comb
    out = [Fraction(1)]
    for m in range(1, count):
        s = Fraction(0)
        for k in range(m):
            s += comb(m + 1, k) * out[k]
        out.append(-s / (m + 1))
    return out


_EULER = None


def euler_const():
    """Ball for Euler's constant, by the Euler-Maclaurin formula.

    gamma = H_n - log n - 1/(2n) + sum_{j=1}^{J} B_2j / (2j n^2j) + R with
    |R| <= |B_(2J+2)| / ((2J+2) n^(2J+2)) (the series is enveloping).
    """
    global _EULER
    if _EULER is None:
        from fractions import Fraction
        n, big_j = 256, 12
        bern = bernoulli_numbers(2 * big_j + 3)
        exact = sum(Fraction(1, k) for k in range(1, n + 1)) - Fraction(1, 2 * n)
        for j in range(1, big_j + 1):
            exact += bern[2 * j] / (2 * j * n ** (2 * j))
        rem = abs(bern[2 * big_j + 2]) / ((2 * big_j + 2) * n ** (2 * big_j + 2))
        val = sub(from_fraction(exact.numerator, exact.denominator), log(from_int(n)))
        r = from_fraction(rem.numerator, rem.denominator)
        _EULER = (val[0] - r[1], val[1] + r[1])
    return _EULER
