"""Exact finite checks for protected arrays with periodic displacements.

The all-diameter estimate and the coloring existence proof are analytic.
These tests exercise their relabeling, integration and box geometry.
"""

from fractions import Fraction as F
from itertools import product
from math import ceil, floor


def require(condition, explanation):
    if not condition:
        raise ArithmeticError(explanation)


def displacement(n, k, period):
    return F((3 * (n % period) + 5 * (k % period)) % 11 - 5, 64)


def relabeling():
    # Rational carrier suffices for this polynomial and residue identity.
    omega = F(10, 7)
    total = 0
    for n, y, a, l, k in product(
        (-100_000, -3, 0, 100_000), (F(-29, 3), F(541, 5)),
        (F(-1), F(3, 5)), range(5), (-123, 0, 45),
    ):
        period = 8
        beta, gamma = 2 * n * omega - a, omega * n * n - y
        # The table index on a representative trajectory can be very far away.
        index = k + (beta - beta % period) * l + gamma - gamma % period
        require(index.denominator == 1 and int(index) % period == k % period,
                "changing affine representatives changed a transverse residue")
        direct = (k + omega * (n + l) ** 2 + displacement(n + l, k, period)
                  - y - a * l)
        lifted = (index + omega * l * l + (beta % period) * l + gamma % period
                  + displacement(n % period + l, int(index), period))
        require(direct == lifted, "incorrect transverse relabeling")
        total += 1
    return total


def section_integration():
    # Integrate over a 1-dimensional section with protected open intervals.
    # One evaluation clips intervals, the other integrates exact multiplicity.
    radius = F(1, 8)
    old_period, period, count = 2, 8, 6
    section = (F(-13, 6), F(9, 7))
    protected = [(F(-4), F(-3, 2)), (F(-1), F(2, 3)), (F(1), F(2))]
    pieces = [(max(section[0], a), min(section[1], b)) for a, b in protected]
    for beta, gamma in product((F(-5, 3), F(1, 9)), (F(70, 3), F(-2))):
        centers = []
        labels = set()
        for l in range(count):
            phase = F(7, 5) * l * l + beta * l + gamma
            lo = floor(section[0] - phase) - 2
            hi = ceil(section[1] - phase) + 2
            for k in range(lo, hi + 1):
                w = k + phase + displacement(l, k, old_period)
                if section[0] - radius < w < section[1] + radius:
                    label = (l % period, k % period)
                    require(label not in labels, "repeated jitter inside a short section")
                    labels.add(label)
                    centers.append(w)
        mass = sum(max(0, min(w + radius, b) - max(w - radius, a))
                   for w in centers for a, b in pieces)
        integral = 0
        for a, b in pieces:
            endpoints = sorted({a, b} | {v for w in centers for v in
                                         (w - radius, w + radius) if a < v < b})
            for left, right in zip(endpoints, endpoints[1:]):
                midpoint = (left + right) / 2
                integral += (right - left) * sum(abs(w - midpoint) < radius for w in centers)
        require(mass == integral and mass > 0, "section integration identity")
    # A wide section can expose two labels with one shared table entry.
    eligible = range(0, 9)
    aliases = {k for k in eligible if k % period == 0}
    require(aliases == {0, 8}, "transverse period alias control")
    # For displacement on [-1/8,1/8], two identical half-interval success
    # events have empty probability 1/2 when they reuse a table entry.
    shifts = (-radius / 2, radius / 2)
    independent_misses = sum(x < 0 and y < 0 for x, y in product(shifts, repeat=2))
    one_cell_tables = [{0: shift} for shift in shifts]
    shared_misses = sum(all(table[k % period] < 0 for k in aliases)
                        for table in one_cell_tables)
    require(F(shared_misses, 2) == F(1, 2) > F(independent_misses, 4),
            "shared-event independence control")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def rotated_boxes():
    # The columns of this rational orthogonal matrix have no zero entries.
    # Use a rational Householder reflection to include a steep transverse axis.
    normal = (1, 2, 3)
    basis = [tuple(F(int(i == j)) - F(2 * normal[i] * normal[j], 14)
                   for i in range(3)) for j in range(3)]
    require(all(dot(v, w) == int(i == j) for i, v in enumerate(basis)
                for j, w in enumerate(basis)), "orthogonal test directions")
    ntests = 0
    for permutation in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        long, side, thin = [basis[h] for h in permutation]
        axis = max(range(3), key=lambda i: abs(long[i]))
        if long[axis] < 0:
            long = tuple(-x for x in long)
        transverse = [j for j in range(3) if j != axis]
        for lengths in ((512, 256, F(1, 65536)), (512, 1, F(1, 128))):
            for radial, s, t in product((-1, 1), repeat=3):
                target = radial * long[axis] * lengths[0] / 8
                w = tuple((s * lengths[1] * x + t * lengths[2] * y) / (32 * 9)
                          for x, y in zip(side, thin))
                point = tuple(x + (target - w[axis]) * v / long[axis]
                              for x, v in zip(w, long))
                require(point[axis] == target, "wrong slice plane")
                require(all(abs(dot(point, v)) < length / 2
                            for v, length in zip((long, side, thin), lengths)),
                        "transverse slice escapes rotated box")
                sheared = tuple(w[h] - w[axis] * long[h] / long[axis] for h in transverse)
                require(dot(sheared, sheared) >= dot(w, w), "shear contracts normal vector")
                ntests += 1
    return ntests


def quadratic_twists():
    """Certify two nearby labels for all real linear and constant phases.

    At N=80 and transverse period 2, omit multiples of 3 and use the
    old shift (-1 or +1)/16 according to the joint label parity.
    Work in fixed-point units 1/scale on a circle of circumference 2.
    """
    from math import isqrt

    scale = 2 ** 24
    circumference = 2 * scale
    last = 79
    root_floor = isqrt(2 * scale * scale)
    samples = [
        (l, root_floor * l * l + k * scale + (1 if (l + k) % 2 else -1) * (scale // 16))
        for l in range(last + 1) if l % 3 for k in range(2)
    ]
    intervals = [(0, circumference)]
    certified = 0
    while intervals:
        left, right = intervals.pop()
        middle = (left + right) // 2
        # The square-root floor contributes less than l^2 fixed-point units.
        error = last * (right - middle) + last ** 2
        radius = scale // 8 - error
        if radius > 0:
            ordered = sorted((base + l * middle) % circumference for l, base in samples)
            wrapped = ordered + [p + circumference for p in ordered[:2]]
            if all(wrapped[i + 2] - p < 2 * radius for i, p in enumerate(ordered)):
                # Every open arc of length 2*radius contains at least two samples.
                certified += 1
                continue
        require(left < middle < right, "uncovered affine twist")
        intervals.extend(((left, middle), (middle, right)))
    # Remove the quadratic term. At zero slope a half-integral target is missed.
    linear_only = [base - root_floor * l * l for l, base in samples]
    distances = [abs((x - scale // 2 + scale) % circumference - scale) for x in linear_only]
    require(min(distances) > scale // 8, "linear carrier must miss this target")
    return certified


def scale_parameters():
    for m in range(1, 33):
        exponent = 20 * (m + 1) ** 2
        require(exponent > 1 + m * (3 * m + 4) + 2 * m,
                "insufficient progression length for differencing")
        rotation = (exponent * (4 + 2 * (m + 2))).bit_length()
        h = 100
        b = (2 ** rotation) * h
        require(b - (32 * (m + 1)).bit_length() >
                exponent * ((4 + 2 * (m + 2)) * h + 8),
                "copy reused before Weyl recovery in scale control")
        require(2 * (m + 2) * h + 7 > (m + 2) * (2 * h - 1),
                "later perturbations can exceed earlier tolerance")


if __name__ == "__main__":
    n = relabeling()
    section_integration()
    boxes = rotated_boxes()
    intervals = quadratic_twists()
    scale_parameters()
    print(f"PASS: {n} label identities, 4 section integrals, {boxes} box slices, "
          f"{intervals} certified affine-phase intervals, 32 dimension schedules, and negative controls.")
