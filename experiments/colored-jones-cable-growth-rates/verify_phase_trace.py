"""Check the phase sum independently using traces of powers of roots of unity."""

import argparse
from collections import Counter
from functools import cache
from math import gcd


@cache
def traces(order):
    # Subtract the proper-order roots from the sum over all order-th roots.
    values = [order] + [0] * (order - 1)
    for divisor in range(1, order):
        if order % divisor == 0:
            lower = traces(divisor)
            for exponent in range(order):
                values[exponent] -= lower[exponent % divisor]
    return tuple(values)


def squared_trace(coefficients, order):
    table = traces(order)
    return sum(
        left * right * table[(i - j) % order]
        for i, left in coefficients.items()
        for j, right in coefficients.items()
    )


def phase(slope, winding, n, a):
    first_color = 1 - winding * (n - 1)
    h = (first_color - a * n) % (2 * winding)
    exponent = slope * (n * a * a + 2 * a * h)
    return (exponent + 2 * winding * ((a + h - 1) % 2)) % (4 * winding)


def check(omit_endpoint):
    count = 0
    for winding in range(2, 22):
        order = 4 * winding
        for slope in (-5, -2, 1, 3):
            if gcd(slope, winding) != 1:
                continue
            for n in range(order, 2 * order):
                g = gcd(n, winding)
                if g == 1:
                    continue
                coefficient = Counter()
                for a in range(-winding, winding + 1):
                    weight = a if abs(a) == winding else 2 * a
                    if omit_endpoint and a == winding:
                        weight = 0
                    coefficient[phase(slope, winding, n, a)] += weight
                if squared_trace(coefficient, order) <= 0:
                    raise ValueError(f"vanishing coefficient at {(n, slope, winding)}")

                shift = slope * order // g
                difference = Counter()
                for exponent, weight in coefficient.items():
                    difference[(exponent + shift) % order] += weight
                    difference[exponent] -= weight
                endpoint = phase(slope, winding, n, winding)
                difference[(endpoint + shift) % order] -= 2 * winding
                difference[endpoint] += 2 * winding
                for a in range(-winding, -winding + 2 * winding // g):
                    difference[phase(slope, winding, n, a)] -= 4 * winding
                if squared_trace(difference, order) != 0:
                    raise ValueError(f"incorrect endpoint coefficient at {(n, slope, winding)}")
                count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omit-endpoint", action="store_true")
    config = parser.parse_args()
    try:
        count = check(config.omit_endpoint)
    except ValueError as exc:
        parser.exit(1, f"{exc}\n")
    print(f"Checked nonvanishing and endpoint corrections by trace in {count} residue classes.")


if __name__ == "__main__":
    main()
