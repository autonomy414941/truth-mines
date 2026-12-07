"""Exact finite calculations for the singular-inner interpolation rank bounds."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def tent(radius, index):
    return max(0, min(index + 1, 2 * radius + 1 - index))


def tent_energy(radius):
    return (radius + 1) * (2 * radius**2 + 4 * radius + 3) // 3


def check_tents():
    for radius in range(1, 65):
        values = [tent(radius, n) for n in range(2 * radius + 1)]
        energy = sum(x * x for x in values)
        overlap = sum(x * y for x, y in zip(values, values[1:]))
        require(energy == tent_energy(radius), "squared tent mass")
        require(energy - overlap == radius + 1, "translation energy")
        require(Fraction(energy - overlap, energy) ==
                Fraction(3, 2 * radius**2 + 4 * radius + 3), "normalized loss")
    # A uniform amplitude on the same support has first-order edge loss.
    require(Fraction(1, 33) > Fraction(3, 2 * 16**2 + 4 * 16 + 3),
            "flat packet must give the larger defect")


def check_fibers(steps, radii):
    """Certify each radical lower bound by squaring its two nonnegative sides."""
    points = list(product(*(range(2 * m + 1) for m in radii)))
    amplitudes = {n: prod(tent(m, k) for m, k in zip(radii, n)) for n in points}
    masses = Counter()
    frequencies = {n: sum(h * k for h, k in zip(steps, n)) for n in points}
    for n, value in amplitudes.items():
        masses[frequencies[n]] += value**2
    total = sum(masses.values())
    require(total == prod(map(tent_energy, radii)), "mass under pushforward")
    strict = False
    for j, step in enumerate(steps):
        fiber_overlaps = Counter()
        for n in points:
            predecessor = list(n)
            predecessor[j] -= 1
            fiber_overlaps[frequencies[n]] += amplitudes[n] * amplitudes.get(tuple(predecessor), 0)
        for p, mass in masses.items():
            square = mass * masses[p - step]
            lower_square = fiber_overlaps[p]**2
            require(square >= lower_square, "fiber affinity bound")
            strict |= square > lower_square
        radius = radii[j]
        loss = 1 - Fraction(sum(fiber_overlaps.values()), total)
        require(loss == Fraction(radius + 1, tent_energy(radius)), "unfolded kernel loss")
    return len(masses), strict


def check_collisions():
    for steps, radii in [((1, -2), (3, 6)), ((5, 10, -3), (3, 2, 4)),
                         ((Fraction(3, 2), Fraction(-1, 2)), (5, 2))]:
        size, strict = check_fibers(steps, radii)
        require(size < prod(2 * m + 1 for m in radii) and strict,
                "colliding fibers must improve some local Cauchy bound")
    size, strict = check_fibers((1, 32), (2, 3))
    require(size == 35 and not strict, "separated fibers preserve affinities")


def window(offset, width):
    return max(0, 1 - abs(Fraction(offset) / width))


def check_operator():
    # A rational autocorrelation kernel and an anchor with both signs of offsets.
    radius = 16
    support = range(-2 * radius, 2 * radius + 1)
    kernel = {g: Fraction(sum(tent(radius, k) * tent(radius, k - g)
                              for k in range(2 * radius + 1)), tent_energy(radius))
              for g in support}
    anchor = 1
    targets = (anchor, 0, 3)
    error = {anchor: 0, 0: 0, 3: Fraction(1, 128)}
    width = Fraction(1, 4)
    changes = {t: max(0, 1 - kernel[t - anchor] - error[t]) for t in targets}
    require(changes[0] > 0 and changes[3] > 0, "both corrections are active")
    require(sum(changes.values()) <= Fraction(1, 16), "correction norm budget")
    require(sum(kernel[g] * window(g, width) for g in support) == 1, "kernel window mass")
    for t in targets:
        for g in support:
            output = anchor + g
            coeff = (kernel[g] + changes.get(output, 0)) * window(output - t, width)
            if output == t:
                require(1 - coeff == error[t], "prescribed interpolation error")
            else:
                require(coeff == 0, "off-diagonal and negative-output modes")
    require(window(-1, 2) > 0 and kernel[-2] > 0,
            "a broad window leaks across zero on the constant input")
    require(sum(kernel[g] * window(g, 2) for g in support) > 1,
            "a broad window loses the mass normalization")


def check_anchor_phase():
    # At x = 1 place |nu| at i and give it polar phase -i.
    # Squared distances to 1 of the four successive powers of i are integers.
    squared_distances = (0, 2, 4, 2)
    anchor = 1
    for target in (1, 5, 9):
        require(squared_distances[(target - 1) % 4] == 0, "phase-corrected target")
        require(squared_distances[(target - anchor) % 4] == 0, "relative moment")
        require(squared_distances[target % 4] > 0, "absolute moment need not concentrate")
    require(squared_distances[(2 - anchor) % 4] > 0, "outside the affine progression")


def check_difference_sets():
    cases = 0
    for length in range(1, 15):
        for spacing in range(2, 38):
            interval = range(-length, length + 1)
            image = {a + spacing * b for a, b in product(interval, repeat=2)}
            width = 2 * length + 1
            require(len(image) == width + 2 * length * min(spacing, width),
                    "relation crossover")
            require(sum(g >= 0 for g in image) * 2 == len(image) + 1,
                    "nonnegative spectral half")
            cases += 1
    require(len({a + 2 * b for a, b in product(range(-4, 5), repeat=2)}) < 81,
            "counting integer words overstates rank after collisions")
    # Character labels coalesce on a grid exactly when they agree modulo its order.
    frequencies = (-8, 0, 1, 8)
    require(len({p % 17 for p in frequencies}) == len(frequencies), "orthogonal grid")
    require(len({p % 16 for p in frequencies}) < len(frequencies), "aliased grid")
    return cases


if __name__ == "__main__":
    check_tents()
    check_collisions()
    check_operator()
    check_anchor_phase()
    cases = check_difference_sets()
    print(f"PASS: 64 tent identities, four fiber laws, window, norm and polar-phase controls, "
          f"{cases} relation crossovers and grid aliasing")
