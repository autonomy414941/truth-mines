"""Check a rational radial dual certificate with Arb enclosures."""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path

from flint import arb, ctx

from cuts import read_cut


def ball(value):
    value = Fraction(value)
    return arb(value.numerator) / value.denominator


def omega(t):
    if t < 4:
        return (-t * t / 4).hypgeom_0f1(arb(2))
    return 2 * t.bessel_j(1) / t


def certify(certificate, bound):
    constant = Fraction(certificate['constant'])
    if not 0 < constant <= bound:
        raise ValueError('Objective exceeds the requested bound')
    coefficients = defaultdict(Fraction, {Fraction(0): constant, Fraction(1):
                                           Fraction(certificate['unit'])})
    derivative = Fraction(certificate['derivative'])
    for cut in certificate['cuts']:
        weight = Fraction(cut['weight'])
        if weight < 0:
            raise ValueError('Negative cut weight')
        terms, rhs = read_cut(cut)
        if rhs:
            raise ValueError('Expected a homogeneous cut')
        for r2, coefficient in terms:
            coefficients[r2] -= weight * coefficient
    if sum(coefficients.values()) < 1:
        raise ValueError('Negative margin at the atom at zero')
    limit = ball(coefficients.pop(Fraction(0)))
    if not limit > 0:
        raise ValueError('Spectral function must have a positive limit')
    terms = [(ball(radius2).sqrt(), ball(coefficient))
             for radius2, coefficient in sorted(coefficients.items()) if coefficient]
    d = 2 * ball(derivative)

    # For u=sqrt(x)*J_n(x), the energy u^2+u'^2/q decreases when q increases.
    # Its value at x=4 gives |J_n(x)| <= 1/sqrt(x) for x>=4.
    x = arb(4)
    for order in (1, 2, 3):
        j = x.bessel_j(order)
        slope = x.bessel_j(order - 1) - x.bessel_j(order + 1)
        q = 1 - (order**2 - ball(Fraction(1, 4))) / x**2
        if not (q > 0 and 4 * j**2 + (j / 4 + slope)**2 / q < 1):
            raise ValueError('Bessel envelope at four was not established')
    tail = 4
    while not (all(radius * tail > 4 for radius, _ in terms)
               and limit > abs(d) / arb(tail).sqrt() + sum(
                   2 * abs(c) / ((r * tail) * (r * tail).sqrt()) for r, c in terms)):
        tail *= 2
        if tail > 2**26:
            raise ValueError('Tail did not close')

    @lru_cache(maxsize=8192)
    def value(t):
        t = ball(t)
        return limit + d * t.bessel_j(2) + sum(c * omega(r * t) for r, c in terms)

    # The integral over S^3 gives |Omega''|<=1/4. The Bessel recurrences
    # give Omega''(x)=-2 J_1(x)/x+6 J_2(x)/x^2, with a sharper large-x bound.
    global_curvature = [(r, abs(c) * r**2, abs(c) * r**2 / 4) for r, c in terms]
    def curvature(left):
        total = abs(d) * (1 + 1 / left) / left.sqrt() if left > 4 else abs(d)
        for radius, coefficient, maximum in global_curvature:
            s = radius * left
            if s > 4:
                decaying = coefficient * (2 + 6 / s) / (s * s.sqrt())
                if decaying < maximum:
                    total += decaying
                    continue
            total += maximum
        return total

    pending = [(Fraction(0), Fraction(tail))]
    checked = 0
    margin = float('inf')
    while pending:
        left, right = pending.pop()
        f_left, f_right = value(left), value(right)
        if f_left < 0 or f_right < 0:
            raise ValueError(f'Negative spectral value near [{float(left)}, {float(right)}]')
        width = ball(right - left)
        error = curvature(ball(left)) * width**2 / 8
        lower = min(f_left.lower(), f_right.lower()) - error
        if lower > 0:
            margin = min(margin, float(lower.lower()))
            checked += 1
        else:
            if right - left < Fraction(1, 2**23):
                raise ValueError(f'Unresolved spectral interval at {float(left)}')
            mid = (left + right) / 2
            pending.extend(((mid, right), (left, mid)))
    print(f'PASS: bound {constant} <= {bound}; {len(terms)} radii, {checked} intervals, '
          f'tail from {tail}, finite margin {margin:.3g}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--bound', type=Fraction, required=True)
    args = parser.parse_args()
    ctx.prec = 128
    certify(json.loads(args.certificate.read_text()), args.bound)


if __name__ == '__main__':
    main()
