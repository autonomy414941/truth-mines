"""Exact finite checks for the interval-cube identities in README.md."""

import argparse
from collections import Counter
from itertools import product
from math import comb, prod
import sys


def integer_cubes(support, order):
    """Recover a cube from its base and its order-many adjacent vertices."""
    corners = tuple(product((0, 1), repeat=order))
    for base, *adjacent in product(support, repeat=order + 1):
        shifts = [point - base for point in adjacent]
        vertices = tuple(base + sum(h * bit for h, bit in zip(shifts, corner))
                         for corner in corners)
        if all(point in support for point in vertices):
            yield vertices


def cyclic_cubes(support, order, period):
    corners = tuple(product((0, 1), repeat=order))
    for base in support:
        for shifts in product(range(period), repeat=order):
            vertices = tuple((base + sum(h * bit for h, bit in zip(shifts, corner)))
                             % period for corner in corners)
            if all(point in support for point in vertices):
                yield vertices


def numerator(cubes, values, signs):
    return sum(prod(values[point].conjugate() if sign < 0 else values[point]
                    for point, sign in zip(vertices, signs))
               for vertices in cubes)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(control):
    # These Gaussian integers stay far within exact binary64 integer range.
    roots = (1, 1j, -1, -1j)
    cube_total = 0
    for order, size in product(range(2, 4), range(2, 7)):
        interval = range(size)
        period = size if control == "wrap" else 4 * size + 1
        cubes = sorted(integer_cubes(interval, order))
        cyclic = sorted(cyclic_cubes(interval, order, period))
        require(cubes == cyclic, "cyclic cubes must lift bijectively")
        cube_total += len(cubes)

        signs = tuple((-1) ** sum(corner) for corner in product((0, 1), repeat=order))
        if control == "conjugation":
            signs = (1,) * (2**order)
        nonnegative = numerator(cubes, {n: 1j for n in interval}, signs)
        require(nonnegative == len(cubes), "constant unit phase must have norm one")
        values = {n: roots[(n * n + n // 2 + 1) % 4] for n in interval}
        raw = numerator(cubes, values, signs)
        require(raw.imag == 0 and raw.real >= 0, "cube numerator must be real and nonnegative")

        degree_limit = order + (control == "phase-degree")
        for degree in range(degree_limit):
            twisted = {n: value * roots[comb(n, degree) % 4]
                       for n, value in values.items()}
            require(numerator(cubes, twisted, signs) == raw,
                    f"polynomial twist failed at order {order}, degree {degree}")

        middle = range(1, size)
        shifted = {n + 3: values[n] for n in middle}
        # Only cubes contained in the support contribute in the larger ambient group.
        transferred = numerator(cyclic_cubes(shifted, order, 4 * (size + 6) + 1),
                                shifted, signs)
        require(transferred == numerator(integer_cubes(middle, order), values, signs),
                "cube numerator must transfer unchanged")

        expectation_sum = 0
        for signs_at_points in product((-1, 1), repeat=size):
            expectation_sum += numerator(cubes, dict(enumerate(signs_at_points)), signs)
        even_multiplicity = sum(all(count % 2 == 0 for count in Counter(vertices).values())
                                for vertices in cubes)
        require(expectation_sum == 2**size * even_multiplicity,
                "the independent-sign average must count even multiplicities")
        require(even_multiplicity <= sum(len(set(cube)) < 2**order for cube in cubes),
                "each nonzero expectation must have a vertex collision")

    for root in roots[1:]:
        for length in range(1, 65):
            terms = sum(root**n for n in range(length))
            require((root - 1) * terms == root**length - 1,
                    "geometric sum must give the resonant phase")
    return cube_total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", choices=("wrap", "phase-degree", "conjugation"))
    args = parser.parse_args()
    try:
        count = verify(args.control)
    except ValueError as error:
        print(f"Failed: {error}", file=sys.stderr)
        return 1
    if args.control:
        print("Failed: the negative control was accepted", file=sys.stderr)
        return 2
    print(f"Certified finite identities on {count} interval cubes and 192 geometric sums.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
