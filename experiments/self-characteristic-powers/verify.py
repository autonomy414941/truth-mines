"""Rational certificates for the quartic Fourier-fixed densities."""

from fractions import Fraction
from math import comb, factorial, isqrt


def check(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label}: got {actual}, expected {expected}")


def fourier_quartic(coefficients):
    # The coordinates are 1, y^2, y^4 times exp(-y^2/2).
    a, b, c = coefficients
    return (a + b + 3 * c, -b - 6 * c, c)


def root_series(c, order):
    # The normalized square root on the imaginary axis squares to
    # exp(u) * (1 + 6*c*u + 4*c*u^2), where u = pi*t^2.
    root = [Fraction(1)]
    polynomial = [Fraction(1), 6 * c, 4 * c]
    for n in range(1, order + 1):
        target = sum(p / factorial(n - k)
                     for k, p in enumerate(polynomial) if k <= n)
        interior = sum(root[k] * root[n-k] for k in range(1, n))
        root.append((target - interior) / 2)
    return root


def generator_parameter(r, beta=Fraction(0)):
    squared = (1, beta**2 - 2*r, r*r)
    spectrum = fourier_quartic(squared)
    raw = [a + b for a, b in zip(squared, spectrum)]
    c = raw[2] / raw[0]
    check("normalized generator shape", raw[1] / raw[0], -3 * c)
    return c


def root_entry(c, s):
    """Enclose exp(-s/2) sqrt(1-6cs+4cs^2) for 0 <= s <= 1."""
    if not 0 <= s <= 1:
        raise ValueError("exponential enclosure domain")
    p = 1 - 6*c*s + 4*c*s*s
    scale = 2**72
    floor_root = isqrt((scale**2 * p.numerator) // p.denominator)
    root_lower = Fraction(floor_root, scale)
    root_upper = root_lower + Fraction(1, scale)
    check("square-root enclosure", root_lower**2 <= p < root_upper**2, True)
    exp_upper = sum((-s/2)**n / factorial(n) for n in range(17))
    exp_lower = exp_upper + (-s/2)**17 / factorial(17)
    return exp_lower * root_lower, exp_upper * root_upper


def gram_interval(c):
    differences = [(-1)**j * comb(5, j) for j in range(6)]
    entries = [root_entry(c, Fraction(lag**2, 64)) for lag in range(6)]
    lower = upper = Fraction(0)
    for j, left in enumerate(differences):
        for k, right in enumerate(differences):
            lo, hi = entries[abs(j-k)]
            weight = left * right
            if weight < 0:
                lo, hi = hi, lo
            lower += weight * lo
            upper += weight * hi
    return lower, upper


def main():
    middle = Fraction(1, 3)
    for c in (Fraction(0), Fraction(2, 9), Fraction(2, 7), middle,
              Fraction(4, 9)):
        poly = (1, -3 * c, c)
        check("Fourier fixed point", fourier_quartic(poly), poly)

    check("strict positivity margin", 1 - 9 * middle / 4, Fraction(1, 4))
    check("negative tenth moment coefficient",
          root_series(middle, 5)[5], Fraction(-727, 11520))
    check("negative coefficient within generator range",
          root_series(Fraction(2, 9), 6)[6], Fraction(-2453, 138240))
    check("Gaussian control", root_series(Fraction(0), 7),
          [Fraction(1, 2**n * factorial(n)) for n in range(8)])

    entry_floors = (976755546413, 909328986852, 804592462791,
                    674018142776, 534485885934)
    for lag, expected in enumerate(entry_floors, start=1):
        lower, upper = root_entry(middle, Fraction(lag**2, 64))
        check("finite witness entry", expected <= 10**12*lower <= 10**12*upper < expected + 1, True)
    lower, upper = gram_interval(middle)
    check("six-point Gram certificate",
          Fraction(-304, 10**6) < lower <= upper < Fraction(-303, 10**6), True)
    check("same Gram test on the Gaussian", gram_interval(Fraction(0))[0] > 0, True)

    for k in range(25):
        r = Fraction(k, 48)
        denominator = 2 - 2 * r + 3 * r * r
        c = generator_parameter(r)
        check("upper endpoint factorization", (Fraction(2, 7)-c)*7*denominator,
              4 * (1 - 2 * r) * (1 + r))
    check("left endpoint", generator_parameter(Fraction(0)), 0)
    check("right endpoint", generator_parameter(Fraction(1, 2)), Fraction(2, 7))
    # Dropping positivity of the generator would admit the far endpoint.
    outside = Fraction(2, 3)
    check("signed-square construction", generator_parameter(outside), Fraction(4, 9))
    check("signed generator spectrum at zero", 1 - 2*outside, -Fraction(1, 3))
    r, beta = Fraction(1, 4), Fraction(1, 2)
    check("admissible complex generator", beta**2 < 4*r*(1-2*r), True)
    check("complex image", generator_parameter(r, beta), Fraction(2, 31))
    check("real image at the same r", generator_parameter(r), Fraction(2, 27))
    # The density of the proposed generator at the quadratic's vertex is
    # negative if one keeps only the real-generator constraint on r.
    beta = Fraction(1)
    v = -beta / (4*r)
    check("inadmissible complex generator", 1-2*r + 2*beta*v + 4*r*v*v, -Fraction(1, 2))
    print("PASS: Fourier identities, generator range and complex controls")
    print("c=1/3: tenth-order coefficient -727/11520; Gaussian has positive Gram form")
    print("six-point Gram form strictly between -304/1000000 and -303/1000000")


if __name__ == "__main__":
    main()
