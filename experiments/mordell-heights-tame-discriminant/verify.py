"""Replay exact checks of the tame discriminants and polynomial examples."""

import argparse
from itertools import product
from math import isqrt


class DiscriminantMismatch(ValueError):
    """The computed local exponent disagrees with the formula under test."""


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        exponent += 1
        n //= p
    return exponent


def characteristic(element, x, y):
    """Return trace, second elementary symmetric function, and norm."""
    a, b, c = element
    d, e, f = -2 * y * c, a + 3 * x * c, b
    g, h, i = -2 * y * f, d + 3 * x * f, e
    return (
        a + e + i,
        a * e - b * d + a * i - c * g + e * i - f * h,
        a * (e * i - f * h) - d * (b * i - h * c) + g * (b * f - e * c),
    )


def field_exponent(x, y, p):
    """Enlarge the integral lattice through index-p extensions until saturated."""
    exponent = valuation(-108 * (y * y - x**3), p)
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    denominator = 1
    while exponent >= 2:
        for pivot in range(3):
            for suffix in product(range(p), repeat=2 - pivot):
                # One representative per projective point modulo p.
                weights = (0,) * pivot + (1,) + suffix
                element = tuple(
                    sum(weight * entry for weight, entry in zip(weights, row))
                    for row in zip(*basis)
                )
                divisor = denominator * p
                coeffs = characteristic(element, x, y)
                if all(coeff % divisor**j == 0 for j, coeff in enumerate(coeffs, 1)):
                    break
            else:
                continue
            break
        else:
            return exponent
        basis = [tuple(p * c for c in column) for column in basis]
        basis[pivot] = element
        denominator = divisor
        exponent -= 2
    return exponent


def has_rational_root(x, y, positive_divisors):
    # A root of the monic cubic must divide its nonzero constant term.
    return any(
        z**3 - 3 * x * z + 2 * y == 0
        for d in positive_divisors
        for z in (d, -d)
    )


def divisors(n):
    return {
        d for i in range(1, isqrt(n) + 1) if n % i == 0 for d in (i, n // i)
    }


def examples(p):
    for a, b, u, v in product(range(7), range(7), (-1, 1, 2), (1, 2, 3)):
        x, y = u * p**a, v * p**b
        roots = (d * p**j for d in divisors(2 * v) for j in range(b + 1))
        if y * y != x**3 and not has_rational_root(x, y, roots):
            yield x, y
    # Equal valuations can leave an even gap exponent with either unit sign.
    for a, b, u in product(range(3), range(1, 5), range(1, p)):
        x, y = p ** (2 * a), p ** (3 * a) * (1 + u * p**b)
        roots = (d * p**j for d in divisors(2 * (1 + u * p**b)) for j in range(3 * a + 1))
        if not has_rational_root(x, y, roots):
            yield x, y


def check_exponents(control):
    count = 0
    for p in (5, 7, 11, 13):
        local_cases = set()
        for x, y in examples(p):
            k = y * y - x**3
            a, b, gap_exponent = valuation(x, p), valuation(y, p), valuation(k, p)
            total = 2 * b < 3 * a and b % 3 != 0
            expected = 2 if total else gap_exponent % 2
            if control == "omit":
                expected = gap_exponent % 2
            if control == "keep":
                expected = min(2, gap_exponent)
            actual = field_exponent(x, y, p)
            if actual != expected:
                raise DiscriminantMismatch(
                    f"({x}, {y}) at p={p}: field exponent {actual}, expected {expected}"
                )

            square = pow((k // p**gap_exponent) % p, (p - 1) // 2, p) == 1
            possible = gap_exponent % 6 in (2, 4) and square
            if total and not possible:
                raise ValueError(f"({x}, {y}) at p={p}: missed locally possible prime")
            if gap_exponent % 6 in (2, 4):
                local_cases.add((total, square))
            count += 1
        if local_cases != {(False, False), (False, True), (True, True)}:
            raise ValueError(f"Missing local cases at p={p}: {local_cases}")
    return count


def check_family():
    # The original generator satisfies theta^3 - 3 theta + 4 = 0.
    if has_rational_root(1, 2, divisors(4)):
        raise ValueError("The fixed generator does not define a cubic field")
    # The identities below have degree at most six in t.
    for t in range(7):
        x = t * t - 4 * t + 1
        y = 2 * t**3 - 3 * t * t + 6 * t - 7
        index = t**3 - 3 * t + 4
        if y * y - x**3 != 3 * index * index:
            raise ValueError("Incorrect gap identity")
        if y != (2 * t + 5) * x + 12 * (2 * t - 1):
            raise ValueError("Incorrect coprimality identity")
        if characteristic((-2, t, 1), 1, 2) != (0, -3 * x, -2 * y):
            raise ValueError("Incorrect fixed-field identity")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    controls = parser.add_mutually_exclusive_group()
    controls.add_argument("--omit-total-ramification", dest="control", action="store_const", const="omit")
    controls.add_argument("--keep-square-factors", dest="control", action="store_const", const="keep")
    args = parser.parse_args()
    try:
        count = check_exponents(args.control)
        check_family()
    except DiscriminantMismatch as error:
        parser.exit(3 if args.control else 1, f"{error}\n")
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    print(f"Checked {count} tame field discriminant exponents and the fixed-field family.")


if __name__ == "__main__":
    main()
