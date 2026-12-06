"""Check finite cable and Gauss identities by integer cyclotomic arithmetic."""

import argparse
from functools import cache
from itertools import product
from math import gcd


def divide(dividend, divisor):
    """Return quotient and remainder for a monic divisor, low coefficients first."""
    work = list(dividend)
    degree = len(divisor) - 1
    quotient = [0] * max(0, len(work) - degree)
    for k in range(len(quotient) - 1, -1, -1):
        quotient[k] = work[k + degree]
        for j, coefficient in enumerate(divisor):
            work[k + j] -= quotient[k] * coefficient
    return tuple(quotient), tuple(work[:degree])


@cache
def cyclotomic(order):
    poly = (-1,) + (0,) * (order - 1) + (1,)
    for factor in range(1, order):
        if order % factor == 0:
            poly, remainder = divide(poly, cyclotomic(factor))
            if any(remainder):
                raise ValueError("inexact cyclotomic division")
    return poly


class Ring:
    """Integers adjoined a primitive root of unity of a given order."""

    def __init__(self, order):
        self.order = order
        self.modulus = cyclotomic(order)
        self.degree = len(self.modulus) - 1
        self.zero = (0,) * self.degree
        self.powers = tuple(
            self.reduce((0,) * exponent + (1,)) for exponent in range(order)
        )
        self.one = self.powers[0]

    def reduce(self, poly):
        _, remainder = divide(poly, self.modulus)
        return remainder + (0,) * (self.degree - len(remainder))

    def power(self, exponent):
        return self.powers[exponent % self.order]

    def add(self, *polys):
        return tuple(map(sum, zip(*polys))) if polys else self.zero

    def scale(self, coefficient, poly):
        return tuple(coefficient * value for value in poly)

    def multiply(self, a, b):
        poly = [0] * (2 * self.degree - 1)
        for i, left in enumerate(a):
            if left:
                for j, right in enumerate(b):
                    poly[i + j] += left * right
        return self.reduce(poly)

    def product(self, *polys):
        total = self.one
        for poly in polys:
            total = self.multiply(total, poly)
        return total


def jet_powers(ring, *terms):
    """Evaluate a Laurent polynomial and t d/dt before reduction at the root."""
    return (
        ring.add(*(ring.scale(c, ring.power(k)) for k, c in terms)),
        ring.add(*(ring.scale(k * c, ring.power(k)) for k, c in terms)),
    )


def jet_product(ring, left, right):
    a, da = left
    b, db = right
    return ring.multiply(a, b), ring.add(ring.multiply(a, db), ring.multiply(da, b))


def habiro_jet(ring, color, length):
    term = total = (ring.one, ring.zero)
    for s in range(1, length + 1):
        factor = jet_powers(ring, (4 * color, 1), (-4 * color, 1), (4 * s, -1), (-4 * s, -1))
        term = jet_product(ring, term, factor)
        total = tuple(ring.add(a, b) for a, b in zip(total, term))
    return total


def check_color(ring, order, slope, winding, color, copies, sine, root_value, control):
    # t = q^(1/4), so the generic numerator derivative here is 4D.
    exponent = -slope * winding * (order**2 - 1) + slope * ((color**2 - 1) // winding)
    weight = jet_powers(ring, (exponent, 1))
    brace = jet_powers(ring, (2 * color, 1), (-2 * color, -1))
    prefactor = jet_product(ring, weight, brace)
    companion = habiro_jet(ring, abs(color), abs(color) - 1)
    direct = prefactor
    for _ in range(copies):
        direct = jet_product(ring, direct, companion)

    fold = (2 * color + order - 1) // (2 * order)
    residue = abs(color - fold * order)
    if residue == 0:
        multiplier = -4 * order * fold
        if fold % 2 == 0:
            multiplier = -multiplier
        expected = ring.scale(multiplier, ring.product(weight[0], *([root_value] * copies)))
    else:
        short = habiro_jet(ring, abs(color), residue - 1)
        expected = prefactor
        for _ in range(copies):
            expected = jet_product(ring, expected, short)
        expected = expected[1]

        if 2 * residue < order and fold:
            long = ring.add(*(
                ring.multiply(sine[length - residue], sine[length + residue])
                for length in range(residue, order - residue)
            ))
            sign = -1 if (fold + residue - 1) % 2 else 1
            multiplier = -4 * order * copies * fold * sign
            if control == "reverse-long-sign":
                multiplier = -multiplier
            term = ring.product(weight[0], long, *([short[0]] * (copies - 1)))
            expected = ring.add(expected, ring.scale(multiplier, term))

    if direct[1] != expected:
        raise ValueError(f"derivative split differs at {(order, slope, winding, color, copies)}")


def check_cables(control):
    count = 0
    for order in range(2, 12):
        ring = Ring(4 * order)
        sine = [ring.one]
        for s in range(1, order):
            factor = ring.add(ring.power(2 * s - order), ring.scale(-1, ring.power(-2 * s - order)))
            sine.append(ring.multiply(sine[-1], factor))
        root_value = ring.add(*(ring.multiply(value, value) for value in sine))
        for slope, winding, copies in product((-3, 1, 2), range(2, 6), (1, 2, 3)):
            if gcd(slope, winding) != 1:
                continue
            for color in range(1 - winding * (order - 1), 2 + winding * (order - 1), 2 * winding):
                check_color(ring, order, slope, winding, color, copies, sine, root_value, control)
                count += 1
    return count


def check_coprime_multipliers(ring, n, p, w, b):
    indices = [a for a in range(1 - w, w) if (a * n - b) % (2 * w) == 0]
    coefficient = ring.add(*(
        ring.scale(a if a % 2 else -a, ring.power(p * n * a * a)) for a in indices
    ))
    if len(indices) != (1 if n % 2 else 2) or coefficient == ring.zero:
        raise ValueError(f"incorrect coprime multiplier at {(n, p, w)}")


def check_noncoprime_phases(ring, n, p, w, b, g, control):
    def phase(a):
        sign = -1 if (1 - n) * a % 2 else 1
        return ring.scale(sign, ring.power(p * (2 * a * b - n * a * a)))

    if any((a * n - b) % (2 * w) == 0 for a in range(-w, w + 1)):
        raise ValueError(f"multiple in noncoprime class {(n, p, w)}")
    l = 2 * w // g
    step = 4 * w * p // g
    if control == "reverse-phase":
        step = -step
    z = ring.power(step)
    for a in range(-w, w + 1):
        if phase(a + l) != ring.multiply(phase(a), z):
            raise ValueError(f"phase shift differs at {(n, p, w, a)}")
    doubled = ring.add(*(
        ring.scale(a if a in (-w, w) else 2 * a, phase(a)) for a in range(-w, w + 1)
    ))
    if doubled == ring.zero:
        raise ValueError(f"Gauss coefficient vanishes at {(n, p, w)}")
    z_minus_one = ring.add(z, ring.scale(-1, ring.one))
    correction = ring.add(
        ring.scale(2 * w, ring.multiply(phase(w), z_minus_one)),
        ring.scale(4 * w, ring.add(*(phase(a) for a in range(-w, -w + l)))),
    )
    if ring.multiply(doubled, z_minus_one) != correction:
        raise ValueError(f"Gauss coefficient split differs at {(n, p, w)}")


def check_phases(control):
    good = bad = 0
    for w in range(2, 19):
        ring = Ring(4 * w)
        for p in (-3, -1, 1, 2, 5):
            if gcd(p, w) != 1:
                continue
            for n in range(4 * w):
                b = 1 if n % 2 else 1 + w
                g = gcd(n, w)
                if g == 1:
                    check_coprime_multipliers(ring, n, p, w, b)
                    good += 1
                else:
                    check_noncoprime_phases(ring, n, p, w, b, g, control)
                    bad += 1
    return good, bad


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", choices=("reverse-long-sign", "reverse-phase"))
    args = parser.parse_args()
    try:
        if args.control != "reverse-phase":
            print(f"Checked {check_cables(args.control)} signed color derivatives.")
        if args.control != "reverse-long-sign":
            good, bad = check_phases(args.control)
            print(f"Checked {good} coprime and {bad} noncoprime phase classes.")
    except ValueError as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
