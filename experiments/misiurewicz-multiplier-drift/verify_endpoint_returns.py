"""Certify finite endpoint examples directly from the critical orbit and its derivatives."""

from dataclasses import dataclass
from fractions import Fraction


PRECISION = 640
SCALE = 1 << PRECISION


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def floor_scaled(value):
    return (value.numerator * SCALE) // value.denominator


def ceil_scaled(value):
    return -floor_scaled(-value)


@dataclass(frozen=True)
class Interval:
    """Closed intervals with integer endpoints measured in units of 2**-PRECISION."""

    lo: int
    hi: int

    @classmethod
    def enclose(cls, lo, hi):
        return cls(floor_scaled(lo), ceil_scaled(hi))

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        products = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(products) // SCALE, -((-max(products)) // SCALE))

    def __truediv__(self, other):
        require(other.lo > 0 or other.hi < 0, "division interval includes zero")
        return self * Interval.enclose(Fraction(SCALE, other.hi), Fraction(SCALE, other.lo))

    def times(self, integer):
        a, b = self.lo * integer, self.hi * integer
        return Interval(min(a, b), max(a, b))

    def overlaps(self, other):
        return self.lo <= other.hi and other.lo <= self.hi


ZERO = Interval(0, 0)
ONE = Interval(SCALE, SCALE)


def arctan_reciprocal(q):
    """Bound the alternating series using two successive partial sums."""
    total = Fraction(0)
    for j in range(PRECISION):
        term = Fraction((-1) ** j, (2 * j + 1) * q ** (2 * j + 1))
        previous = total
        total += term
        if abs(term) * SCALE < 1:
            return Interval.enclose(min(previous, total), max(previous, total))
    raise ValueError("arctangent precision")


def critical_value(c, period):
    z = ZERO
    for _ in range(period):
        z = z * z + c
    return z


def isolate(period, leading):
    q = Fraction(1, 4**period)
    delta = Interval.enclose(q, q)
    prediction = ONE.times(-2) + leading * delta
    # Deliberately loose bracket. The two orbit signs certify existence.
    margin = ceil_scaled(200 * period * q * q)
    left, right = prediction.lo - margin, prediction.hi + margin
    require(critical_value(Interval(left, left), period).lo > 0, "left root bracket")
    require(critical_value(Interval(right, right), period).hi < 0, "right root bracket")
    for _ in range(PRECISION):
        mid = (left + right) // 2
        if right - left <= 1 << (3 * period + 10):
            break
        value = critical_value(Interval(mid, mid), period)
        if value.lo > 0:
            left = mid
        elif value.hi < 0:
            right = mid
        else:
            raise ValueError("working precision cannot certify midpoint sign")
    root = Interval(left, right)
    z = c = root
    spatial = parameter = ONE
    for j in range(1, period):
        if j == 1:
            require(z.hi < 0, "negative critical value")
        else:
            require(z.lo > 0, "positive intermediate orbit")
        factor = z.times(2)
        spatial = spatial * factor
        parameter = parameter * factor + ONE
        z = z * z + c
    require(z.overlaps(ZERO) and parameter.hi < 0, "unique simple return in bracket")
    # R(w,c) = R(0,c) + spatial*w^2 + O(w^4). At its center
    # the fixed-point derivative in c is parameter and d(multiplier)/dc = 2*spatial*parameter.
    inverse_derivative = ONE / (spatial * parameter).times(2)
    center_residual = (root - prediction).times(16**period)
    width_residual = (inverse_derivative.times(16**period) / leading.times(2) - ONE).times(4**period)
    return center_residual, width_residual


def within(observed, target, tolerance):
    error = observed - target
    return max(abs(error.lo), abs(error.hi)) < floor_scaled(tolerance)


def main():
    pi = arctan_reciprocal(5).times(16) - arctan_reciprocal(239).times(4)
    leading = pi * pi * Interval.enclose(Fraction(3, 2), Fraction(3, 2))
    short, long = 24, 48
    lower = isolate(short, leading)
    upper = isolate(long, leading)
    gap = ONE.times(long - short)
    center_slope = (upper[0] - lower[0]) / gap
    width_slope = (upper[1] - lower[1]) / gap
    expected_center = leading * leading / ONE.times(6)
    expected_width = leading / ONE.times(2)
    accuracy = Fraction(1, 100000)
    require(within(center_slope, expected_center, accuracy), "center drift slope")
    require(within(width_slope, expected_width, accuracy), "inverse multiplier slope")
    require(not center_slope.overlaps(ZERO), "frozen repelling multiplier control")
    require(not center_slope.overlaps(ZERO - expected_center), "reversed center drift control")
    require(not width_slope.overlaps(expected_width.times(2) / ONE.times(3)),
            "omitted derivative of the center equation")
    print("PASS: exact period-24 and period-48 centers, multiplier derivatives, both drift slopes and three controls.")


if __name__ == "__main__":
    main()
