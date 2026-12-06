#!/usr/bin/env python3
"""Exact finite checks for the oscillation, material transport and profile estimates."""

from fractions import Fraction as Q
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mean(values, weights):
    return sum(x * w for x, w in zip(values, weights)) / sum(weights)


def dyadic_variances(shells):
    # Two angular sectors per shell, with the final disk left unsplit radially.
    depth = len(shells) - 1
    areas = [Q(3, 4 ** (k + 1)) for k in range(depth)] + [Q(1, 4**depth)]
    total = Q(0)
    for j in range(depth + 1):
        values = [x for sector in shells[j:] for x in sector]
        weights = [w / 2 for w in areas[j:] for _ in range(2)]
        center = mean(values, weights)
        total += mean([(x - center) ** 2 for x in values], weights)
    return total


def recursive_variances(shells):
    center = sum(shells[-1], Q(0)) / 2
    variance = (shells[-1][0] - center) ** 2
    total = variance
    for left, right in reversed(shells[:-1]):
        ring = Q(left + right, 2)
        within = (left - ring) ** 2
        variance = (3 * within + variance) / 4 + Q(3, 16) * (ring - center) ** 2
        center = (3 * ring + center) / 4
        total += variance
    return total


def check_annuli():
    for data in product((-2, 0, 3), repeat=6):
        shells = list(zip(data[::2], data[1::2]))
        actual = dyadic_variances(shells)
        require(actual == recursive_variances(shells), "dyadic variance identity")
        centers = [Q(x + y, 2) for x, y in shells]
        within = sum((Q(x - y, 2)) ** 2 for x, y in shells)
        jumps = sum((x - y) ** 2 for x, y in zip(centers, centers[1:]))
        require(actual <= 12 * (within + jumps), "annular energy bound")
    radial = [(0, 0), (1, 1), (2, 2)]
    require(dyadic_variances(radial) > 0, "lost radial jump goes undetected")
    require(dyadic_variances([(1, -1)] * 3) == 3, "lost angular variance")
    # Exact tail for sum of (l+1)^2 / 2^l, proved by telescoping.
    def tail(k):
        return Q(2 * k * k + 8 * k + 12, 2**k)
    for k in range(30):
        require(tail(k) - tail(k + 1) == Q((k + 1) ** 2, 2**k),
                "dyadic overlap multiplier")


def check_stopping():
    # Integer cells translated at unit time steps, in the frame of a fixed center.
    # Some trajectories return to the ball after their first exit.
    start = [-2, -1, 0, 1, 2]
    paths = [[x, x + 1, x + 5, x - 1, x + 4] for x in start]
    radius = 4
    stop_cost = 0
    exited = 0
    for time_slice in zip(*paths):
        require(len(set(time_slice)) == len(start), "transport must preserve cell mass")
    for path in paths:
        for previous, current in zip(path, path[1:]):
            stop_cost += (current - previous) ** 4
            if abs(current) >= radius:
                exited += 1
                break
    terminal_outside = sum(abs(path[-1]) >= radius for path in paths)
    require(0 < terminal_outside < exited, "terminal outside mass vs first exits")
    require((radius - max(map(abs, start))) ** 4 * exited <= 4**3 * stop_cost,
            "stopped displacement fourth moment")
    returning = [path for path in paths if abs(path[-2]) < radius <= max(map(abs, path[:-2]))]
    require(bool(returning), "endpoint-only stopping mutation should miss a first exit")


def check_material_variance():
    labels = [Q(x) for x in (-2, 1, 3, -1, 0, 4, -3, 2)]
    location = [4, 1, 6, 3, 0, 7, 5, 2]
    current = [Q(0)] * len(labels)
    for i, j in enumerate(location):
        current[j] = labels[i]
    for mask in range(1, 2 ** len(labels)):
        source = [i for i in range(len(labels)) if mask & (1 << i)]
        copied = [current[location[i]] for i in source]
        originals = [labels[i] for i in source]
        require(copied == originals, "particle labels changed")
        c = sum(current) / len(current)
        initial_cost = sum((value - c) ** 2 for value in originals)
        require(initial_cost <= sum((value - c) ** 2 for value in current),
                "transported subset variance test")
    mutated = current.copy()
    mutated[4], mutated[1] = mutated[1], mutated[4]
    require(sorted(current) == sorted(mutated) and mutated[location[0]] != labels[0],
            "label reassignment should break material transport")


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def check_angular_flux():
    radius = 5
    drift = (Q(2), Q(-1))
    detected_time_shift = detected_exponent = 0
    for t in range(-4, 5):
        for expansion in (Q(3, 2), Q(2), Q(7, 3)):
            normal = (Q(1 - t*t, 1 + t*t), Q(2*t, 1 + t*t))
            tangent = (-normal[1], normal[0])
            initial = tuple(radius * x for x in normal)
            velocity = tuple(expansion * (x + c) for x, c in zip(initial, drift))
            position = tuple(v - c for v, c in zip(velocity, drift))
            angular = tuple(expansion * radius * x for x in tangent)
            travel_derivative = -dot(position, angular) / dot(position, velocity)
            hit_derivative = tuple(a + travel_derivative * v for a, v in zip(angular, velocity))
            require(dot(position, hit_derivative) == 0, "circle hitting constraint")
            angle_derivative = det(position, hit_derivative) / dot(position, position)
            initial_flux = radius * (radius + dot(normal, drift))
            flux_ratio = initial_flux / dot(position, velocity)
            require(angle_derivative == expansion**2 * flux_ratio > 0, "angular Jacobian")
            detected_time_shift += angle_derivative != det(position, angular) / dot(position, position)
            detected_exponent += angle_derivative != expansion * flux_ratio
    require(detected_time_shift > 0 and detected_exponent == 27,
            "fixed-time angle and linear-area mutations must be detected")


def check_frequency_summation():
    # Rational majorant of the two Fourier estimates in (8).
    def weight(ball_index, mode):
        if mode <= ball_index:
            return Q(1, 2 ** (ball_index - mode))
        return Q(1, 2 ** ((mode - ball_index) // 2))

    powers = [Q(1, 2**i) for i in range(21)]
    partial = sum(weight(0, k) for k in range(-20, 41))
    require(partial == sum(powers) + 1 + 2 * sum(powers[1:-1]) + powers[-1],
            "one-sided dyadic weights")
    for energies in product((0, 1, 2), repeat=5):
        output = [sum(weight(i, k) * b for k, b in enumerate(energies))
                  for i in range(-8, 13)]
        require(sum(x*x for x in output) <= 25 * sum(b*b for b in energies),
                "free-center convolution bound")
    # Removing either side's decay repeats the contribution of one unit mode.
    for coarse in (True, False):
        indices = range(-32, 33)
        bad = [1 if (i < 0) == coarse else weight(i, 0) for i in indices]
        require(sum(x*x for x in bad) > 25, "missing frequency decay must fail")


def check_diffusion_errors():
    # beta=1/2 and every other dyadic slab give rational errors.
    amplitude = Q(1, 4)
    errors = [Q(2, 2**j) for j in range(16)]
    corrected = [max(amplitude - error, 0) for error in errors]
    require(all(x >= amplitude/2 for x in corrected[4:]), "eventual active slabs")
    require(sum(x*x for x in corrected) >= len(corrected[4:]) * (amplitude/2)**2,
            "energy cost of completed slabs")
    require(max(amplitude - errors[0], 0) == 0 < corrected[-1],
            "scale-independent defect must defeat the lower bound")


def poly_product(left, right):
    coeff = [Q(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coeff[i + j] += a * b
    return coeff


def integrate(poly, lo, hi):
    return sum(c * (hi**(i+1) - lo**(i+1)) / (i+1) for i, c in enumerate(poly))


def check_radial_shells():
    # Use squared radius z: area divided by pi is dz; energy divided by pi is
    # integral 4z |dtheta/dz|^2 dz. This polynomial patch is C^1 at its edges.
    left, right = Q(1, 4), Q(1)
    bubble = [Q(1)]
    for root in (left, left, right, right):
        bubble = poly_product(bubble, [-root, 1])
    shape = poly_product(bubble, [-(left + right) / 2, 1])
    require(integrate(shape, left, right) == 0 < integrate(bubble, left, right),
            "signed radial shell must have zero area mean")
    norm = integrate(poly_product(shape, shape), left, right)

    def energy(poly, lo, hi):
        derivative = [i * c for i, c in enumerate(poly) if i > 0]
        density = [4 * c for c in poly_product(derivative, derivative)]
        return integrate([Q(0)] + density, lo, hi)

    unit_energy = energy(shape, left, right)
    coefficients = [Q(1), Q(-2), Q(1, 3), Q(0), Q(4, 5)]
    masses = []
    dirichlet = Q(0)
    for k, amplitude in enumerate(coefficients):
        scale = Q(1, 4**k)
        physical = [amplitude * c / scale**i for i, c in enumerate(shape)]
        masses.append(integrate(poly_product(physical, physical), scale*left, scale))
        dirichlet += energy(physical, scale*left, scale)
    require(dirichlet == unit_energy * sum(b*b for b in coefficients),
            "scale invariance of radial Dirichlet integral")
    for j in range(len(masses)):
        direct = 4**j * sum(masses[j:])
        predicted = norm * sum(b*b / 4**k for k, b in enumerate(coefficients[j:]))
        require(direct == predicted, "radial variance and area weights")


def main():
    check_annuli()
    check_stopping()
    check_material_variance()
    check_angular_flux()
    check_frequency_summation()
    check_radial_shells()
    check_diffusion_errors()
    print("PASS: 729 dyadic models, stopped transport, 255 material subsets, 27 angular flux cases, 243 frequency models, radial sharpness, diffusion errors and negative controls")


if __name__ == "__main__":
    main()
