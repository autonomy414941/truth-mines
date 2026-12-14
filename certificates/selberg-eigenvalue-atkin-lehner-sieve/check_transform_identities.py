"""Numerical check of the identities that turn the spectral integrals of the trace formula
into functionals of g (proof.md, section "From h to g").

For g = B_m the transform is h(r) = delta^2 sinc(delta r / 2)^4 cos(m delta r).  The script
integrates the r-side expressions numerically (floating point, composite Simpson rule) and
compares them with the enclosures of spline_basis.py:

    int h(r) r tanh(pi r) dr                              = identity[m]
    (1/2pi) int h(r) psi(1 + ir) dr                       = psi_one[m]
    (1/2pi) int h(r) psi(1/2 + ir) dr                     = psi_half[m]
    h(i/2)                                                = constant[m]
    (1 / (2 sin t)) int e^(-2tr) / (1 + e^(-2 pi r)) h(r) dr = elliptic[sin^2 t][m]
    (1/2pi) int h(r) dr                                   = B_m(0)

This is a consistency check with tolerance 1e-6, not a step of the proof.
"""
import cmath
import math
import sys
from fractions import Fraction

import ball
import spline_basis

DELTA = Fraction(1, 4)
CUTOFF = 3000.0
STEP = 0.01


def digamma(z):
    """psi(z) for complex z with positive real part (recurrence and asymptotic series)."""
    shift = 0j
    while z.real < 12:
        shift -= 1 / z
        z += 1
    inv = 1 / z
    inv2 = inv * inv
    return shift + cmath.log(z) - inv / 2 - inv2 * (1 / 12 - inv2 * (1 / 120 - inv2 * (1 / 252 - inv2 / 240)))


def transform(m, r):
    d = float(DELTA)
    if r == 0:
        return d * d
    x = d * r / 2
    return d * d * (math.sin(x) / x) ** 4 * math.cos(m * d * r)


def simpson(fn, lo, hi, step):
    n = int(round((hi - lo) / step))
    n += n % 2
    h = (hi - lo) / n
    total = fn(lo) + fn(hi)
    for i in range(1, n):
        total += (4 if i % 2 else 2) * fn(lo + i * h)
    return total * h / 3


def main():
    d = float(DELTA)
    basis = spline_basis.SplineBasis(DELTA, 8)
    worst = 0.0
    for m in (0, 3, 6):
        # the integrand r h(r) tanh(pi r) decays like r^-3; its mean beyond the cutoff is
        # delta^2 (2/delta)^4 (3/8) r^-3 for m = 0 and has mean 0 for m >= 3
        ident = 2 * simpson(lambda r: transform(m, r) * r * math.tanh(math.pi * r), 0.0, CUTOFF, STEP)
        if m == 0:
            ident += 2 * (16 / d ** 2) * (3 / 8) / (2 * CUTOFF ** 2)
        psi_one = 2 * simpson(lambda r: transform(m, r) * digamma(1 + 1j * r).real, 0.0, CUTOFF, STEP) / (2 * math.pi)
        psi_half = 2 * simpson(lambda r: transform(m, r) * digamma(0.5 + 1j * r).real, 0.0, CUTOFF, STEP) / (2 * math.pi)
        zero = 2 * simpson(lambda r: transform(m, r), 0.0, CUTOFF, STEP) / (2 * math.pi)
        constant = d * d * (math.sinh(d / 4) / (d / 4)) ** 4 * math.cosh(m * d / 2)
        pairs = [("identity", ident, basis.identity[m]), ("psi(1+ir)", psi_one, basis.psi_one[m]),
                 ("psi(1/2+ir)", psi_half, basis.psi_half[m]), ("constant", constant, basis.constant[m]),
                 ("g(0)", zero, ball.from_exact(basis.value_at_zero[m]))]
        for sin2 in spline_basis.ELLIPTIC_SIN2:
            theta = math.asin(math.sqrt(float(sin2)))
            integral = simpson(lambda r: math.exp(-2 * theta * r) / (1 + math.exp(-2 * math.pi * r)) * transform(m, r)
                               if r > -100 else 0.0, -60.0, 60.0, 0.002)
            pairs.append(("elliptic %s" % sin2, integral / (2 * math.sin(theta)), basis.elliptic[sin2][m]))
        for name, numeric, enclosure in pairs:
            rigorous = ball.mid_float(enclosure)
            error = abs(numeric - rigorous)
            worst = max(worst, error)
            if error > 1e-6:
                raise RuntimeError("%s for B_%d: r-side %r, g-side %r" % (name, m, numeric, rigorous))
        print("B_%d: %d identities agree" % (m, len(pairs)))
    print("PASS: largest difference %.1e" % worst)
    return 0


if __name__ == "__main__":
    sys.exit(main())
