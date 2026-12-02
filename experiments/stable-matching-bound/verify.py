"""Check the two-orientation potential certificate with integer intervals."""

import argparse
import json
from fractions import Fraction
from functools import lru_cache
from math import factorial
from pathlib import Path

UNIT = 10**30
DEGREE = 38


class InvalidCertificate(ValueError):
    """A required inequality could not be certified."""


def require(condition, description):
    if not condition:
        raise InvalidCertificate(description)


def ceildiv(x, y):
    return -(-x // y)


@lru_cache(maxsize=32768)
def exp_minus(x):
    """Outward integer endpoints for UNIT times exp(-x), for rational x >= 0."""
    require(x >= 0, "negative exponential argument")
    shifts = 0
    while x > 1:
        x /= 2
        shifts += 1
    scaled = x * UNIT
    left = scaled.numerator // scaled.denominator
    right = ceildiv(scaled.numerator, scaled.denominator)
    low = high = UNIT
    for order in range(DEGREE, 0, -1):
        low, high = (
            UNIT - ceildiv(right * high, UNIT * order),
            UNIT - left * low // (UNIT * order),
        )
    # Even alternating Taylor truncation on [0,1], error <= 1/(DEGREE+1)!.
    low = max(0, low - ceildiv(UNIT, factorial(DEGREE + 1)))
    for _ in range(shifts):
        low, high = low * low // UNIT, ceildiv(high * high, UNIT)
    return low, high


def allowance(a, c, h_units):
    """Round the guaranteed contribution of the three reversed occurrences down."""
    previous = max(1, c - 1)
    first_cutoff = max(6, c + 1)
    second_cutoff = 1 + max(6, previous + 1)
    child = h_units[c] // 2 if c == 1 else h_units[c]
    next_child = h_units[previous] // 2 if previous == 1 else h_units[previous]
    least = min(
        max(0, a + 1 - max(6, u + 1)) * h_units[u]
        + max(0, u - first_cutoff) * child
        + max(0, u - second_cutoff) * next_child
        for u in range(2, a + 1)
    )
    return Fraction(least, 2 * UNIT)


def verify(data, target, reverse=True):
    n, m = data["N"], data["M"]
    require(type(n) is int and type(m) is int and 3 <= n <= m - 2, "cutoffs")
    require(isinstance(data["h"], list) and len(data["h"]) == n, "prefix length")
    require(all(type(v) is str for v in [*data["h"], data["C"]]), "exact strings required")
    tail = Fraction(data["C"])
    h = [Fraction(0)] + [Fraction(v) for v in data["h"]]
    total = sum(h) + tail / n
    h.extend(tail / (d * (d - 1)) for d in range(n + 1, m + 1))
    require(tail >= 2 + Fraction(4, n * (n + 3)), "tail growth")
    require(all(h[d] >= h[d + 1] > 0 for d in range(1, n + 1)), "monotonicity")
    H = [Fraction(0)]
    for d in range(1, m + 1):
        H.append(H[-1] + (d + 1) * h[d])
    A = [Fraction(0), 4 * h[1]] + [H[c] + h[1] + 2 * h[2] for c in range(2, n + 2)]

    def upper(x):
        return exp_minus(x)[1]

    require(2 * upper(2 * h[1]) <= UNIT, "H1")
    require(h[1] >= 2 * h[2] and 2 * h[3] >= h[2], "H4 linear")
    require(upper(h[1]) + upper(4 * h[1] - h[2]) <= UNIT, "H4 exponential")
    require(h[3] <= Fraction(1, 10) and 5 * h[2] <= 8 * h[3], "H5")
    for d in range(2, n + 2):
        require(upper(2 * h[d]) + upper(H[d] + h[2]) <= UNIT, f"H2 at {d}")
    require(target > 1 and target * exp_minus(total)[0] > UNIT, "strict target")

    upper_A = [upper(x) for x in A]
    upper_h = [upper(x) for x in h[:n + 2]]
    h_units = [int(UNIT * x) for x in h]
    rows = uses = 0
    for a in range(3, m + 1):
        t = Fraction(0) if a == m else h[a - 1] + 2 * h[a]
        first = UNIT - upper(2 * h[a])
        upper_t, upper_H = upper(t), upper(H[a])
        for c in range(1, n + 2):
            rows += 1
            lhs = first * (UNIT**2 - upper_t * upper_h[c])
            rhs = upper_H * upper_A[c]
            if lhs >= rhs * UNIT:
                continue
            fee = allowance(a, c, h_units) if reverse and c <= n else Fraction(0)
            require(lhs >= rhs * upper(fee), f"exceptional row a={a}, c={c}")
            uses += 1
    return total, rows, uses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=Path(__file__).with_name("weights.json"))
    parser.add_argument("--target", type=Fraction, default=Fraction("2.7826"))
    parser.add_argument("--one-orientation", action="store_true")
    args = parser.parse_args()
    try:
        weights = json.loads(args.weights.read_text())
        total, rows, uses = verify(weights, args.target, not args.one_orientation)
    except (ValueError, KeyError, TypeError, OSError, ZeroDivisionError) as error:
        parser.exit(1, f"Certificate rejected: {error}\n")
    print(f"S = {total}; exp(S) < {args.target}")
    print(f"{rows} exceptional rows certified, {uses} using the reverse surplus.")


if __name__ == "__main__":
    main()
