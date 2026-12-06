"""Finite exact model of the one-piece window compensation identity."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


# All pieces meet their boundary levels only at their two ends.
# The middle piece crosses some interior horizontal levels three times.
PIECES = (
    (((0, 0), (2, 2)), Q(1, 2)),
    (((0, 0), (0, 3), (2, 1), (4, 4)), Q(1, 3)),
    (((0, 0), (-3, 2)), Q(1, 6)),
)
RADIUS = Q(5, 4)


def translate(path, x, h):
    return [(u + x, v + h) for u, v in path]


def windows(path, whole_section=True):
    """Inspect half-integer levels and integer horizontal window centers."""
    result = []
    for j in range(path[-1][1]):
        level = j + Q(1, 2)
        section = []
        for (x, h), (u, v) in zip(path, path[1:]):
            if min(h, v) < level < max(h, v):
                section.append(x + (u - x) * (level - h) / (v - h))
        if not section:
            raise ValueError("missing horizontal section")
        for center in range(int(min(section)) - 2, int(max(section)) + 3):
            inside = [abs(cut - center) < RADIUS for cut in section]
            if (all(inside) if whole_section else any(inside)):
                result.append((center, level))
    return result


def scan_complete_paths(count):
    probabilities = Counter()
    for sample in product(PIECES, repeat=count):
        polyline = [(0, 0)]
        mass = Q(1)
        for piece, weight in sample:
            polyline.extend(translate(piece[1:], *polyline[-1]))
            mass *= weight
        for event in windows(polyline):
            probabilities[event] += mass
    return probabilities


def compensated(count, whole_section=True):
    kernel = Counter()
    for piece, weight in PIECES:
        for event in windows(piece, whole_section):
            kernel[event] += weight
    endpoints = {(0, 0): Q(1)}
    result = Counter()
    for _ in range(count):
        following = Counter()
        for (x, h), mass in endpoints.items():
            for (v, u), chance in kernel.items():
                result[x + v, h + u] += mass * chance
            for piece, weight in PIECES:
                dx, dh = piece[-1]
                following[x + dx, h + dh] += mass * weight
        endpoints = following
    return result


def check_slit_map():
    # Scale the derivative by pi before comparing, so every test is rational.
    for tau in (Q(4, 3), Q(3, 2), Q(5, 2), Q(9)):
        linear = 2 / (tau ** 2 - 1)
        for v in (Q(-3, 4), Q(-1, 3), Q(0), Q(2, 5), Q(5, 6)):
            direct = linear / (linear - 1 / (v - 1) + 1 / (v + 1))
            expected = (1 - v ** 2) / (tau ** 2 - v ** 2)
            if direct != expected or direct > 1 / tau ** 2:
                raise ValueError("normalized conformal derivative disagrees")
        if linear - 1 / (tau - 1) + 1 / (tau + 1) != 0:
            raise ValueError("slit tip is not a critical point")

    # pi*delta = 2u/(1-u^2) + log((1+u)/(1-u)), u=1/tau.
    # Independently, the moving tip has g'(tau)=0: variation of pi*delta
    # comes only from tau times the variation of pi*C, giving 4/(1-u^2)^2.
    for j in range(10):
        from_map = 2 + Q(2, 2 * j + 1)
        from_moving_tip = Q(4 * (j + 1), 2 * j + 1)
        if from_map != from_moving_tip:
            raise ValueError("odd coefficients of slit half-width disagree")
        if Q(2, 2 * j + 1) == from_moving_tip:
            raise ValueError("omitted linear term in the map went undetected")


if __name__ == "__main__":
    check_slit_map()
    direct = scan_complete_paths(4)
    if direct != compensated(4):
        raise ValueError("complete-path window probabilities disagree with compensation")
    if direct == compensated(4, whole_section=False):
        raise ValueError("partial-section mutation went undetected")
    if direct == compensated(3):
        raise ValueError("missing pre-jump endpoints went undetected")
    print(f"81 marked paths, {len(direct)} positive windows; exact compensation "
          "and slit-map coefficient checks with negative controls passed.")
