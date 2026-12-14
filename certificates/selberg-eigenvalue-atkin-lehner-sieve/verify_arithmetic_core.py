"""Independent checks of the arithmetic building blocks of the certificates.

1. The enumeration of reduced indefinite forms agrees with a direct search.
2. The sums over reduced forms used as hyperbolic weights agree with Dirichlet's class
   number formula  h(D) log eps_D = - sum_a chi_D(a) log sin(pi a / D)  (fundamental D > 0),
   and with the formula for orders for the other discriminants.
3. The counts of reduced definite forms agree with  h(D) = -(1/|D|) sum_a a chi_D(a).
4. The interval arithmetic encloses known constants and is consistent (exp, log, sqrt).
5. The spline functionals agree with an independent numerical quadrature.
6. The exact transform coefficients and quadratic forms agree with direct evaluation.
"""
import math
import random
import sys
from fractions import Fraction

import ball
import class_trace
import positivity_certificate
import reduced_forms
import spline_basis

PI_DIGITS = "3.14159265358979323846264338327950288419716939937510"
LOG2_DIGITS = "0.69314718055994530941723212145817656807550013436025"
EULER_DIGITS = "0.57721566490153286060651209008240243104215933593992"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def kronecker(d, n):
    """Kronecker symbol (d/n) for a discriminant d and n >= 1."""
    result = 1
    while n % 2 == 0:
        n //= 2
        if d % 2 == 0:
            return 0
        if d % 8 in (3, 5):
            result = -result
    a = d % n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                result = -result
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def is_fundamental(d):
    if d % 4 == 1:
        m = abs(d)
    elif d % 16 in (8, 12):
        m = abs(d) // 4
    else:
        return False
    p = 2
    while p * p <= m:
        if m % (p * p) == 0:
            return False
        p += 1
    return True


def check_enumeration():
    count = 0
    for disc in range(5, 2500):
        root = math.isqrt(disc)
        if root * root == disc or disc % 4 not in (0, 1):
            continue
        fast = sorted(reduced_forms.indefinite_reduced_forms(disc))
        slow = sorted(reduced_forms.indefinite_reduced_forms_bruteforce(disc))
        require(fast == slow, "reduced forms differ for discriminant %d" % disc)
        for a, b, c in fast:
            require(b * b + 4 * a * c == disc and abs(root - 2 * a) < b <= root and a <= c,
                    "form is not reduced for discriminant %d" % disc)
        count += 1
    for disc in (10 ** 6 + 1, 3 * 10 ** 6 + 5, 2310 * 2310 * 9 + 4 * 2310, 4 * 9 * 25 * 49 * 13):
        require(sorted(reduced_forms.indefinite_reduced_forms(disc))
                == sorted(reduced_forms.indefinite_reduced_forms_bruteforce(disc)),
                "reduced forms differ for discriminant %d" % disc)
        count += 1
    return count


def dirichlet_weight(d):
    """h(d) log eps_d for a fundamental discriminant d > 0, by Dirichlet's formula (floats)."""
    return -sum(kronecker(d, a) * math.log(math.sin(math.pi * a / d)) for a in range(1, d))


def check_regulators():
    count = 0
    fundamental = {}
    for disc in range(5, 1200):
        root = math.isqrt(disc)
        if root * root == disc or disc % 4 not in (0, 1):
            continue
        sums = class_trace.regulator_sums(disc)
        for g, enclosure in sums.items():
            require(disc % (g * g) == 0, "bad content")
            d = disc // (g * g)
            # write d = f^2 d0 with d0 fundamental
            f = 1
            d0 = d
            for cand in range(math.isqrt(d), 0, -1):
                if d % (cand * cand) == 0 and (d // (cand * cand)) % 4 in (0, 1) and is_fundamental(d // (cand * cand)):
                    f, d0 = cand, d // (cand * cand)
                    break
            require(is_fundamental(d0), "no fundamental discriminant found for %d" % d)
            if d0 not in fundamental:
                fundamental[d0] = dirichlet_weight(d0)
            expected = fundamental[d0] * f
            p = 2
            rest = f
            while rest > 1:
                if rest % p == 0:
                    expected *= 1 - kronecker(d0, p) / p
                    while rest % p == 0:
                        rest //= p
                p += 1
            value = ball.mid_float(enclosure)
            require(abs(value - expected) <= 1e-9 * max(1.0, expected),
                    "regulator sum for discriminant %d content %d: %r vs %r" % (disc, g, value, expected))
            require(enclosure[1] - enclosure[0] < (1 << (ball.PREC - 80)), "regulator enclosure too wide")
            count += 1
    return count


def check_definite():
    count = 0
    for disc in range(-3, -1500, -1):
        if disc % 4 not in (0, 1):
            continue
        weights = class_trace.elliptic_class_weights(disc)
        for g, weight in weights.items():
            d = disc // (g * g)
            if not is_fundamental(d):
                continue
            if d == -3:
                expected = Fraction(1, 3)
            elif d == -4:
                expected = Fraction(1, 2)
            else:
                total = sum(a * kronecker(d, a) for a in range(1, -d))
                require(total % d == 0, "class number formula is not integral for %d" % d)
                expected = Fraction(-total, -d)
            require(weight == expected, "definite class weight for %d content %d" % (disc, g))
            count += 1
    return count


def digits_ball(text):
    whole, frac = text.split(".")
    num = int(whole + frac)
    den = 10 ** len(frac)
    return ball.from_fraction(num, den)[0], ball.from_fraction(num + 1, den)[1]


def check_ball():
    for name, enclosure, text in (("pi", ball.pi_const(), PI_DIGITS), ("log 2", ball.log2_const(), LOG2_DIGITS),
                                  ("Euler", ball.euler_const(), EULER_DIGITS)):
        lo, hi = digits_ball(text)
        require(enclosure[0] <= hi and enclosure[1] >= lo, "%s: enclosure misses the known digits" % name)
        require(enclosure[1] - enclosure[0] < (1 << (ball.PREC - 140)), "%s: enclosure is wider than 2^-140" % name)
    rng = random.Random(20261206)
    for _ in range(300):
        x = Fraction(rng.randint(1, 10 ** 9), rng.randint(1, 10 ** 6))
        bx = ball.from_exact(x)
        back = ball.exp(ball.log(bx))
        require(back[0] <= bx[0] and bx[1] <= back[1], "exp(log x) misses x")
        require(back[1] - back[0] < (bx[1] >> (ball.PREC - 60)) + (1 << 40), "exp(log x) is too wide")
        root = ball.sqrt(bx)
        square = ball.mul(root, root)
        require(square[0] <= bx[0] and bx[1] <= square[1], "sqrt(x)^2 misses x")
        y = Fraction(rng.randint(-10 ** 6, 10 ** 6), 10 ** 5)
        e1 = ball.exp(ball.from_exact(y))
        e2 = ball.exp(ball.from_exact(-y))
        prod = ball.mul(e1, e2)
        require(prod[0] <= ball.ONE <= prod[1], "exp(y) exp(-y) misses 1")
        require(abs(ball.mid_float(e1) - math.exp(float(y))) <= 1e-12 * math.exp(float(y)), "exp differs from math.exp")
        z = ball.sub(ball.mul(bx, ball.inv(bx)), ball.from_int(1))
        require(z[0] <= 0 <= z[1], "x / x misses 1")
    return 3 + 300


GAUSS_X = (-0.9602898564975363, -0.7966664774136267, -0.5255324099163290, -0.1834346424956498,
           0.1834346424956498, 0.5255324099163290, 0.7966664774136267, 0.9602898564975363)
GAUSS_W = (0.1012285362903763, 0.2223810344533745, 0.3137066458778873, 0.3626837833783620,
           0.3626837833783620, 0.3137066458778873, 0.2223810344533745, 0.1012285362903763)


def quadrature(fn, lo, hi, pieces=4):
    total = 0.0
    step = (hi - lo) / pieces
    for i in range(pieces):
        a = lo + i * step
        for x, w in zip(GAUSS_X, GAUSS_W):
            total += w * step / 2 * fn(a + step / 2 * (1 + x))
    return total


def check_spline_functionals():
    delta = Fraction(1, 4)
    d = float(delta)
    count = 20
    basis = spline_basis.SplineBasis(delta, count)

    def value(m, u):
        return d * (float(spline_basis.beta_exact(Fraction(u) / delta - m))
                    + float(spline_basis.beta_exact(Fraction(u) / delta + m))) / 2

    def derivative(m, u, h=1e-6):
        return (value(m, u + h) - value(m, u - h)) / (2 * h)

    checks = 0
    for m in range(count):
        g0 = value(m, 0.0)
        top = (m + 2) * d
        knots = [k * d for k in range(max(0, m - 2), m + 3)]
        ident = bose = sinh = cosh = 0.0
        ell = {s2: 0.0 for s2 in spline_basis.ELLIPTIC_SIN2}
        for a, b in zip(knots, knots[1:]):
            ident += quadrature(lambda u: derivative(m, u) / math.sinh(u / 2), a, b)
            bose += quadrature(lambda u: (value(m, u) - g0) / math.expm1(u), a, b)
            sinh += quadrature(lambda u: (value(m, u) - g0) / (2 * math.sinh(u / 2)), a, b)
            cosh += quadrature(lambda u: value(m, u) * math.cosh(u / 2), a, b)
            for s2 in ell:
                ell[s2] += quadrature(lambda u: value(m, u) * math.cosh(u / 2) / (math.sinh(u / 2) ** 2 + float(s2)), a, b)
        euler = 0.5772156649015329
        # for u beyond the support g = 0, which adds g0 * integral of the kernel over [top, infinity)
        a1 = -euler * g0 - bose - g0 * math.log(-math.expm1(-top))
        a2 = -(euler + 2 * math.log(2)) * g0 - sinh - g0 * math.log(math.tanh(top / 4))
        pairs = [("identity", ball.mid_float(basis.identity[m]), -2 * ident, 2e-7),
                 ("psi(1+ir)", ball.mid_float(basis.psi_one[m]), a1, 1e-9),
                 ("psi(1/2+ir)", ball.mid_float(basis.psi_half[m]), a2, 1e-9),
                 ("constant", ball.mid_float(basis.constant[m]), 2 * cosh, 1e-9)]
        for s2 in ell:
            pairs.append(("elliptic %s" % s2, ball.mid_float(basis.elliptic[s2][m]), ell[s2] / 2, 1e-9))
        for name, rigorous, numeric, tol in pairs:
            require(abs(rigorous - numeric) <= tol * max(1.0, abs(numeric)),
                    "%s of B_%d: %r vs %r" % (name, m, rigorous, numeric))
            checks += 1
        for u in (Fraction(0), Fraction(1, 10), Fraction(1, 4), Fraction(13, 7), Fraction(m, 4) + Fraction(1, 3)):
            got = dict(basis.values_at(ball.from_exact(u))).get(m, (0, 0))
            exact = delta * (spline_basis.beta_exact(u / delta - m) + spline_basis.beta_exact(u / delta + m)) / 2
            require(Fraction(got[0], ball.ONE) <= exact <= Fraction(got[1], ball.ONE), "B_%d(%s) is not enclosed" % (m, u))
            checks += 1
    return checks


def check_transform():
    rng = random.Random(7)
    delta = Fraction(1, 4)
    d = float(delta)
    checks = 0
    for size in (3, 8, 15):
        x = [Fraction(rng.randint(-1000, 1000), 997) for _ in range(size)]
        coeffs = positivity_certificate.transform_coefficients(x, delta, 40)
        for t in (0.05, 0.2, 0.35, 0.5):
            series = sum(float(c) * t ** (2 * n) for n, c in enumerate(coeffs))
            half = d * t / 2
            direct = d * (math.sinh(half) / half) ** 2 * sum(float(v) * math.cosh(j * d * t) for j, v in enumerate(x))
            require(abs(series - direct) <= 1e-9 * max(1.0, abs(direct)), "transform series differs from the direct value")
            checks += 1
        vector = [ball.from_exact(Fraction(rng.randint(-10 ** 6, 10 ** 6), 10 ** 6)) for _ in range(2 * size - 1)]
        form = positivity_certificate.quadratic_form(vector, x)
        direct = sum(x[j] * x[k] * (Fraction(vector[j + k][0], ball.ONE) + Fraction(vector[abs(j - k)][0], ball.ONE)) / 2
                     for j in range(size) for k in range(size))
        require(abs(Fraction(form[0], ball.ONE) - direct) < Fraction(1, 10 ** 30), "quadratic form differs from the double sum")
        checks += 1
    # a positive x with F(0) = 1 has F(it) >= 1; a sign change in x must lower the bound
    positive = [Fraction(4, 3)] * 3
    require(positivity_certificate.transform_lower_bound(positive, delta) >= Fraction(999999, 1000000), "bound for a positive f")
    dipping = [Fraction(40), Fraction(0), Fraction(-36)]
    exact_at_half = sum(float(c) * 0.25 ** n for n, c in enumerate(positivity_certificate.transform_coefficients(dipping, delta, 30)))
    bound = positivity_certificate.transform_lower_bound(dipping, delta)
    require(float(bound) <= exact_at_half + 1e-9 < 1.0, "bound for an f whose transform decreases")
    return checks + 2


def main():
    print("reduced form lists checked against a direct search: %d discriminants" % check_enumeration())
    print("hyperbolic weights checked against Dirichlet's class number formula: %d values" % check_regulators())
    print("definite class numbers checked against the class number formula: %d values" % check_definite())
    print("interval arithmetic checks: %d" % check_ball())
    print("spline functionals checked against numerical quadrature: %d values" % check_spline_functionals())
    print("transform and quadratic form checks: %d" % check_transform())
    print("PASS: arithmetic core")
    return 0


if __name__ == "__main__":
    sys.exit(main())
