"""Exact controls for Jensen–Rényi counterexamples and their block constructions."""

from fractions import Fraction as F
from math import isqrt


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def mix(p, q, weight):
    return tuple(weight * x + (1 - weight) * y for x, y in zip(p, q, strict=True))


def moment(p, order):
    check(sum(p) == 1 and min(p) >= 0, "probability distribution")
    return sum(x ** order for x in p)


def encoded_gap(p, q, order):
    """Return exp(2(1-order) J) for integer orders."""
    mid = mix(p, q, F(1, 2))
    return moment(mid, order) ** 2 / (moment(p, order) * moment(q, order))


def point(size, offset):
    return tuple(F(i == offset) for i in range(size))


def squared_root_sum(p):
    """Coefficients of (sum sqrt(p_i))^2 in the basis 1, sqrt(2)."""
    rational = radical = F(0)
    for value in p:
        for scale in (1, 2):
            square = value / scale
            root = F(isqrt(square.numerator), isqrt(square.denominator))
            if root * root == square:
                if scale == 1:
                    rational += root
                else:
                    radical += root
                break
        else:
            raise ArithmeticError("root outside quadratic basis")
    return rational ** 2 + 2 * radical ** 2, 2 * rational * radical


def quadratic_product(x, y):
    a, b = x
    c, d = y
    return a * c + 2 * b * d, a * d + b * c


def half_order_ratio(p, q):
    """Return exp(2J) as a ratio of elements of the quadratic field."""
    midpoint = squared_root_sum(mix(p, q, F(1, 2)))
    return (quadratic_product(midpoint, midpoint),
            quadratic_product(squared_root_sum(p), squared_root_sum(q)))


def ternary_half_order(a, b, c):
    half = F(1, 2)
    q = mix(b, c, half)
    numerator, denominator = half_order_ratio(a, q)
    # exp(2J)>4 iff the positive radical term exceeds the rational deficit.
    deficit = 4 * denominator[0] - numerator[0]
    radical = numerator[1] - 4 * denominator[1]
    check(radical > 0 and deficit > 0 and 2 * radical**2 > deficit**2,
          "ternary midpoint exceeds all pure pairs at half order")
    for endpoint in (b, c):
        numerator, denominator = half_order_ratio(a, endpoint)
        check(numerator == quadratic_product((4, 0), denominator),
              "two distinct point masses attain log two")
    return 3


def noncommuting_controls():
    x, y = F(3, 5), F(4, 5)
    check(x*x + y*y == 1, "second vector has unit length")
    # For P = diag(1,0) and Q = (x,y)(x,y)^T, [P,Q] has entry xy.
    check(x*y != 0, "projectors do not commute")
    a, b, c = (1 + x*x)/2, x*y/2, y*y/2
    det = a * c - b * b
    check(a + c == 1 and det == F(4, 25) and b > 0, "midpoint invariants")
    previous, current = F(2), F(1)
    checks = 3
    for order in range(2, 13):
        previous, current = current, (a + c) * current - det * previous
        check(current == F(4, 5)**order + F(1, 5)**order, "midpoint power trace")
        check(2**order * current >= 1, "Weyl bound for incompatible inputs")
        checks += 2
    return checks


def main():
    a, b, c = [point(3, i) for i in range(3)]
    total = ternary_half_order(a, b, c) + noncommuting_controls()
    for order in range(2, 13):
        p, q = mix(a, c, F(2, 3)), mix(b, c, F(2, 3))
        check(mix(p, q, F(1, 2)) == (F(1, 3),) * 3, "uniform ternary midpoint")
        value = encoded_gap(p, q, order)
        endpoint = encoded_gap(a, b, order)
        check(value ** 3 < endpoint ** 2, "ternary convexity failure")
        check(encoded_gap(c, c, order) == 1, "equal inputs")
        total += 3
        for m in (1, 2, 3, 4, 9):
            u = (F(1, m),) * m
            z = (F(0),) * m
            e = point(m, 0)
            p1, q1 = e + z, z + u
            p2, q2 = u + z, z + e
            start = encoded_gap(p1, q1, order)
            check(start == encoded_gap(p2, q2, order), "block endpoints agree")
            end = encoded_gap(mix(p1, p2, F(1, 2)), mix(q1, q2, F(1, 2)), order)
            w = F(m) ** (1 - order)
            check(start / end == (1 + w) ** 2 / (4 * w), "twirl defect")
            check((start > end) == (m > 1), "twirl strictness")
            total += 3
    for m in (1, 4, 9, 16, 25):
        p, q = point(m + 1, 0), (F(0),) + (F(1, m),) * m
        numerator, denominator = half_order_ratio(p, q)
        check(numerator[1] == denominator[1] == 0, "rational square-block ratio")
        raw = numerator[0] / denominator[0]
        k = isqrt(m)
        check(raw == F((1 + k) ** 4, 4 * k ** 2), "half order gap")
        check((raw > 4) == (m > 1), "extreme point maximum control")
        total += 3
    print(f"{total} exact checks passed")


if __name__ == "__main__":
    main()
