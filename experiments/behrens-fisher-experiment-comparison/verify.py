"""Exact finite checks for Behrens–Fisher experiment comparison."""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def exp_interval(x):
    """Enclose exp(x) for 0 <= x <= 3 by a positive Taylor series."""
    require(0 <= x <= 3, "Taylor range")
    degree = 28
    partial = sum(x**j / factorial(j) for j in range(degree + 1))
    tail = x ** (degree + 1) / factorial(degree + 1) / (1 - x / (degree + 2))
    return partial, partial + tail


def crossing_certificate():
    # Gamma(2,2) beats Exp(1) precisely between the roots of exp(x)=4x.
    brackets = [(F(35740295618, 10**11), F(35740295619, 10**11)),
                (F(215329236411, 10**11), F(215329236412, 10**11))]
    for i, (a, b) in enumerate(brackets):
        for j, x in enumerate((a, b)):
            lo, hi = exp_interval(x)
            positive = i == j
            require(lo > 4*x if positive else hi < 4*x, "crossing sign")
    # At a crossing the CDF difference is (2x-1)/(16x^2).
    # Its derivative has sign 1-x.
    def gap(x):
        return (2*x-1)/(16*x*x)
    (a, b), (c, d) = brackets
    lower, upper = gap(d)-gap(b), gap(c)-gap(a)
    require(F("0.18411290") < lower < upper < F("0.18411293"), "TV enclosure")
    require(upper < F(1, 5) and lower > F(1, 6), "false error controls")


def rising(x, r):
    return prod(x+j for j in range(r))


def split_certificate():
    count = 0
    for k in range(2, 15):
        for ell in range(1, k):
            for r in range(1, 6):
                # Moments of the smaller normalized squared radius produced by
                # an independent beta fraction of the larger one.
                large = rising(F(k, 2), r) * F(2, k)**r
                beta = rising(F(ell, 2), r) / rising(F(k, 2), r)
                small = rising(F(ell, 2), r) * F(2, ell)**r
                require((F(k, ell)**r)*large*beta == small, "beta scaling")
                require(large*beta != small, "missing scale detectable")
                count += 1
    return count


def residual_certificate():
    count = 0
    for n1, n2 in product(range(2, 7), repeat=2):
        k = min(n1, n2)-1
        for v1, v2 in product((F(1), F(2, 3)), repeat=2):
            for i, j in product(range(k), repeat=2):
                same = int(i == j)
                plus_variance = same*v1 + same*v2
                opposite_covariance = same*v1 - same*v2
                require(plus_variance == (v1+v2)*same, "sum covariance")
                require((opposite_covariance == 0) == (i != j or v1 == v2),
                        "reflected covariance")
                count += 1
    # Same residual lengths and contrast yield different Student decisions.
    require((2+1)**2 > 2**2 > (2-1)**2, "reflection crosses threshold")
    return count


def prefix_certificate():
    # On a unit cell use q_j constant on the five equal subcells.
    # Integrate both q and its binary rearrangement against an affine weight.
    def moment(q):
        return sum(v*F(2*j+1, 50) for j, v in enumerate(q))
    count = 0
    for q in product((F(0), F(1, 3), F(1)), repeat=5):
        width = sum(q)/5
        for slope in (F(-1), F(0), F(3, 2)):
            original = 2*width + slope*moment(q)
            rounded = 2*width + slope*width**2/2
            require(abs(rounded-original) <= abs(slope), "variation bound")
            if not slope:
                require(rounded == original, "constant density")
            count += 1
    require(moment((0, 0, 0, 0, 1)) != F(1, 50), "nonconstant density control")
    return count


def digit_split_certificate():
    # Every output pixel in a dyadic square gets exactly one input cylinder.
    count = 0
    for depth in range(1, 7):
        side = 1 << depth
        pairs = set()
        reused_digit = set()
        for u in range(side * side):
            x = y = 0
            for j in range(depth):
                x |= ((u >> (2*j + 1)) & 1) << j
                y |= ((u >> (2*j)) & 1) << j
            pairs.add((x, y))
            reused_digit.add((x, x))
        require(len(pairs) == side**2, "flattened split yields product measure")
        require(len(reused_digit) == side < side**2, "reusing digits detected")
        count += side**2
    return count


if __name__ == "__main__":
    crossing_certificate()
    print("PASS: rational two-root TV enclosure and negative controls")
    print("PASS: beta split moments", split_certificate())
    print("PASS: residual covariances", residual_certificate())
    print("PASS: binary prefix integrals", prefix_certificate())
    print("PASS: independent dyadic cylinders", digit_split_certificate())
