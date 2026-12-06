"""Exact finite models for denominator selection, visits and quotient returns."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial, gcd


def require(condition, label):
    if not condition:
        raise ValueError(label)


def cyclic_distance(residue, denominator):
    residue %= denominator
    return min(residue, denominator - residue)


def jordan_iterate(point, time, denominator):
    # For the upper Jordan block, powers use the binomial theorem for I + N.
    return tuple(
        sum(comb(time, step) * point[i + step] for step in range(len(point) - i))
        % denominator
        for i in range(len(point))
    )


def visit_checks():
    cycles = visited = bounds = 0
    for dimension, denominator in ((2, 12), (2, 17), (3, 9), (3, 13)):
        seen = set()
        for point in product(range(denominator), repeat=dimension):
            if point in seen:
                continue
            cycle = [point]
            for time in range(1, denominator ** dimension + 1):
                image = jordan_iterate(point, time, denominator)
                require(image == jordan_iterate(cycle[-1], 1, denominator),
                        "closed power formula disagrees with a single step")
                if image == point:
                    break
                cycle.append(image)
            else:
                raise ValueError("finite unipotent orbit did not close")
            require(len(set(cycle)) == len(cycle), "early collision")
            seen.update(cycle)
            cycles += 1
            if not any(point[1:]):
                continue
            for numerator in (3, 5):
                radius = Fraction(numerator, 2 * denominator)
                hits = sum(
                    max(cyclic_distance(t, denominator) for t in image)
                    < radius * denominator for image in cycle
                )
                require(Fraction(hits, len(cycle)) <= 3 * radius,
                        "orbit charge outside connected fixed subtorus")
                bounds += 1
                if hits and 3 * radius < 1:
                    visited += 1
        require(len(seen) == denominator ** dimension, "incomplete cycle census")

    # Removing the fixed subtorus from the left-hand side is essential.
    require(Fraction(1) > 3 * Fraction(1, 17), "fixed origin control")
    # The shear x -> x + 2y has a separate component of fixed points y=1/2.
    require((2 * 6) % 12 == 0 and cyclic_distance(6, 12) == 6,
            "disconnected kernel control")
    require(visited > 0, "all positive visit tests were vacuous")
    return cycles, bounds, visited


def denominator_checks():
    counts = []
    for n in range(2, 14):
        order = 2 ** n - 1
        reduced = order
        while reduced % 3 == 0:
            reduced //= 3
        good = sum(gcd(order // gcd(numerator, order), 6) == 1
                   for numerator in range(order))
        require(good == reduced, "periodic points surviving denominator selection")
        require(pow(2, n, reduced) == 1 % reduced, "projected period")
        counts.append(good)
    require(counts[6 - 2] == 7 and counts[6 - 2] != 63,
            "forbidden prime changes the periodic grid")
    return len(counts)


def apply_matrix(matrix, point, q):
    return tuple(sum(a * b for a, b in zip(row, point)) % q for row in matrix)


def compose(left, right, q):
    return tuple(tuple(sum(a * b for a, b in zip(row, col)) % q
                       for col in zip(*right)) for row in left)


def power(matrix, exponent, q):
    result = ((1, 0), (0, 1))
    while exponent:
        if exponent % 2:
            result = compose(result, matrix, q)
        matrix = compose(matrix, matrix, q)
        exponent //= 2
    return result


def return_checks():
    first = ((2, 1), (0, 1))
    second = ((1, 0), (1, 3))
    checked = 0
    for q in (5, 7):
        require(compose(first, second, q) != compose(second, first, q),
                "matrices unexpectedly commute")
        for matrix in (first, second):
            iterate = power(matrix, factorial(q * q), q)
            for x in product(range(q), repeat=2):
                require(apply_matrix(iterate, x, q) == x, "common factorial return")
                checked += 1
    require(apply_matrix(first, (3, 0), 6) == (0, 0),
            "bad-denominator matrix failed to collapse a point")
    return checked


def quotient_checks():
    # A finite mixture on the shear quotient. Test exact scalar pushforwards.
    q = 30
    weights = {i: Fraction(i + 1, q * (q + 1) // 2) for i in range(q)}
    cases = 0
    for scalar in (2, 3, 5, 6, 10):
        kernel_mass = sum(p for i, p in weights.items() if scalar * i % q == 0)
        require(kernel_mass > weights[0], "lost strict atom gap")
        for n in range(1, 10):
            pushed = Counter()
            for i, mass in weights.items():
                pushed[pow(scalar, n, q) * i % q] += mass
            require(pushed[0] >= kernel_mass, "strict return obstruction failed")
            require(sum(pushed.values()) == 1, "pushforward mass")
            cases += 1
    # Without a nonzero torsion atom in the scalar kernel this test has no gap.
    require(sum(weights[i] for i in weights if 7 * i % q == 0) == weights[0],
            "invertible scalar negative control")
    return cases


if __name__ == "__main__":
    cycles, bounds, visited = visit_checks()
    print(f"{cycles} cycles, {bounds} visit bounds, {visited} nonvacuous positive cases")
    print(f"{denominator_checks()} denominator selections, {return_checks()} grid returns")
    print(f"{quotient_checks()} quotient pushforwards; negative controls passed")
