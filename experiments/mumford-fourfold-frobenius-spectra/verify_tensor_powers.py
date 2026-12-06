"""Compare ordinary subset orbits with products of singleton eigenvalues exactly."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm


def require(condition, message):
    if not condition:
        raise ValueError(message)


def partitions(total, lower=1):
    if total == 0:
        yield ()
    for length in range(lower, total + 1):
        for tail in partitions(total - length, length):
            yield (length, *tail)


def positions_after_power(lengths, exponent):
    positions = []
    start = 0
    for length in lengths:
        positions.extend(start + (i + exponent) % length for i in range(length))
        start += length
    return positions


def subset_spectrum(positions, size):
    # Each cycle of binary words contributes all roots of unity of its length.
    unseen = set(combinations(range(len(positions)), size))
    phases = Counter()
    while unseen:
        subset = next(iter(unseen))
        length = 0
        while subset in unseen:
            unseen.remove(subset)
            subset = tuple(sorted(positions[i] for i in subset))
            length += 1
        phases.update(Fraction(i, length) for i in range(length))
    return phases


def exterior_spectrum(singletons, size):
    return Counter(sum(subset) % 1 for subset in combinations(singletons, size))


def check_powers():
    coset_powers = 0
    for rank in range(1, 9):
        for lengths in partitions(rank):
            order = lcm(*lengths)
            for exponent in range(1, order + 1):
                positions = positions_after_power(lengths, exponent)
                phases = list(subset_spectrum(positions, 1).elements())
                same = all(subset_spectrum(positions, k) == exterior_spectrum(phases, k)
                           for k in range(rank + 1))
                require(same == (exponent % (order & -order) == 0),
                        f"power criterion at {lengths} exponent {exponent}")
                coset_powers += 1
    # The square of a four-cycle is even in sign, but its two-subsets detect it.
    positions = positions_after_power((4,), 2)
    phases = list(subset_spectrum(positions, 1).elements())
    require(subset_spectrum(positions, 4) == exterior_spectrum(phases, 4),
            "top weight of a double swap")
    require(subset_spectrum(positions, 2) != exterior_spectrum(phases, 2),
            "the determinant alone missed the two-swap obstruction")
    return coset_powers


if __name__ == "__main__":
    print(f"PASS: {check_powers()} cycle-type/power pairs and double-swap negative control")
