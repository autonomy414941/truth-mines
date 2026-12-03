"""Exact reference values for a passage time, a discounted exit mass and its control."""

from fractions import Fraction
from functools import cache


NEIGHBOURS = ((0, 1), (0, -1), (1, 0), (-1, 0))


def solve(vertices, *, east_exit=False, tilt=Fraction(1), killing=0):
    """Enumerate subsets directly, without compression or artificial filling."""
    index = {p: i for i, p in enumerate(vertices)}
    east = max(x for x, y in vertices)

    @cache
    def value(mask):
        infections = []
        exits = 0
        reward = Fraction()
        for i, (x, y) in enumerate(vertices):
            if not mask & (1 << i):
                continue
            for dx, dy in NEIGHBOURS:
                neighbour = (x + dx, y + dy)
                if neighbour in index:
                    bit = 1 << index[neighbour]
                    if not mask & bit:
                        infections.append(bit)
                elif east_exit:
                    exits += neighbour[0] == east + 1
                else:
                    reward += tilt ** neighbour[0]
        future = sum((value(mask | bit) for bit in infections), Fraction())
        if east_exit:
            return (1 + future) / (len(infections) + exits)
        return (future + killing * reward / (1 + killing)) / (len(infections) + killing)

    return value(1 << index[(0, 0)])


def log_bounds(tilt):
    """Bound the positive atanh series and its tail for tilt > 1."""
    z = (tilt - 1) / (tilt + 1)
    lower = 2 * sum(z**j / j for j in range(1, 40, 2))
    upper = lower + 2 * z**41 / (41 * (1 - z**2))
    return lower, upper


if __name__ == "__main__":
    square = [(x, y) for x in range(2) for y in range(2)]
    rectangle = [(x, y) for x in range(-1, 2) for y in range(-1, 2)]
    time = solve(square, east_exit=True) / 2
    mass = solve(rectangle, tilt=Fraction(167, 50), killing=4)
    excessive = solve(rectangle, tilt=Fraction(4), killing=4)
    assert time == Fraction(13, 18)
    assert mass == Fraction(2781374698804907, 2789424313200000) < 1
    assert excessive == Fraction(1741375519, 1280240640) > 1
    assert log_bounds(Fraction(167, 50))[0] > 4 * Fraction(3014, 10000)
    lower, upper = log_bounds(Fraction(63, 25))
    assert Fraction(3360941460, 10**10) < 4*lower/11 < 4*upper/11 < Fraction(3360941461, 10**10)
    print("Alm–Parviainen rectangle, mean time per column =", time)
    print("Three-by-three exit masses at tilts 167/50 and 4 =", mass, excessive)
    print("The exact log-series lower bound on mu exceeds 0.336094146.")
