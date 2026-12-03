#!/usr/bin/env python3
"""Checks for the lower bound on the Neumann counting function of convex domains.

README.md states the theorem and its proof. This script checks the constants of the proof and
tests every step of the proof on convex domains whose Neumann spectrum is known in closed form.
It uses the standard library only. Run it from the repository root:

    python3 -O -B experiments/neumann-counting-convex-domains/verify_counting_bound.py

Spectra are kept in units of pi^2: the value x stands for the eigenvalue pi^2 x.
"""
from __future__ import annotations

import bisect
import itertools
import math
import random
import sys
from dataclasses import dataclass
from fractions import Fraction


def fail(message: str) -> None:
    raise SystemExit(f"FAILED: {message}")


# ---------------------------------------------------------------------------------------------
# Constants of the theorem
# ---------------------------------------------------------------------------------------------

def bessel_profile(dimension: int, x: float) -> float:
    """J_nu(x) (x/2)^(-nu) Gamma(nu+1) for nu = dimension/2 - 1: the radial profile of the first
    Dirichlet eigenfunction of a ball in R^dimension. It equals 1 at x = 0."""
    nu = dimension / 2 - 1
    term, total, quarter = 1.0, 1.0, -(x / 2) ** 2
    for m in range(1, 200):
        term *= quarter / (m * (nu + m))
        total += term
        if abs(term) < 1e-18:
            break
    return total


MAX_FLOAT_DIMENSION = 40


def first_zero(dimension: int) -> float:
    """j_{d/2-1,1}: the first positive zero of the Bessel function of order dimension/2 - 1.

    The power series is summed in floating point, which is accurate only in low dimensions: near the
    first zero the profile is of size 1e-4 in dimension 40 and 1e-17 in dimension 200, while the
    rounding error of the sum grows from 1e-14 to 1e-6. So higher dimensions are refused. For all
    dimensions the proofs use the bound j_d >= pi sqrt(d) / 2 instead."""
    if not 2 <= dimension <= MAX_FLOAT_DIMENSION:
        raise ValueError(f"first_zero is computed in floating point only for 2 <= d <= {MAX_FLOAT_DIMENSION}")
    low = 0.0
    while bessel_profile(dimension, low + 0.01) > 0:
        low += 0.01
    high = low + 0.01
    for _ in range(80):
        middle = (low + high) / 2
        if bessel_profile(dimension, middle) > 0:
            low = middle
        else:
            high = middle
    return (low + high) / 2


def profile_sign(dimension: int, x: Fraction) -> int:
    """The sign of bessel_profile at a rational point, in exact arithmetic: a partial sum of the
    alternating series decides the sign once the later terms decrease and the next term is smaller
    than the partial sum. Returns 0 if the sign is not decided at precision 1e-60."""
    nu, quarter = Fraction(dimension, 2) - 1, x * x / 4
    total, term, m = Fraction(1), Fraction(1), 0
    while True:
        following = term * quarter / ((m + 1) * (nu + m + 1))
        if (m + 2) * (nu + m + 2) >= quarter:
            if abs(total) > following:
                return 1 if total > 0 else -1
            if following < Fraction(1, 10 ** 60):
                return 0
        m, term = m + 1, following
        total += term if m % 2 == 0 else -term


def doubling_ratio(dimension: int) -> float:
    """u_d = (pi / (12 j))^2. The growth lemma says N^-(u_d lambda) <= max(1, N(lambda) / 2)."""
    return (math.pi / (12 * first_zero(dimension))) ** 2


def gain(dimension: int) -> float:
    """eps_d = u_d / (2 - u_d): the theorem improves Kroeger's constant by the factor 1 + eps_d."""
    u = doubling_ratio(dimension)
    return u / (2 - u)


def ball_volume(dimension: int) -> float:
    return math.pi ** (dimension / 2) / math.gamma(dimension / 2 + 1)


def log_single_eigenvalue_margin(dimension: int) -> float:
    """log A_d for A_d = (2 pi)^d (d+2)^(1-d/2) / (2 omega_d^2) = 2^(d-1) Gamma(d/2+1)^2 (d+2)^(1-d/2).
    The case N = 1 of the proof needs A_d >= 1 + eps_d."""
    return ((dimension - 1) * math.log(2) + 2 * math.lgamma(dimension / 2 + 1)
            + (1 - dimension / 2) * math.log(dimension + 2))


# ---------------------------------------------------------------------------------------------
# Convex domains with a known Neumann spectrum
# ---------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Domain:
    name: str
    dimension: int
    volume: float
    spectrum: tuple  # every Neumann eigenvalue up to `bound`, ascending, with multiplicity, in units of pi^2
    bound: float
    sides: tuple = ()  # the sides, when the domain is a box


def box(sides: tuple, bound: Fraction) -> Domain:
    """The box with the given rational sides: eigenvalues sum of (n_i / a_i)^2 over integers n_i >= 0."""
    sides = tuple(Fraction(a) for a in sides)
    ranges = [range(math.isqrt(int(bound * a * a)) + 2) for a in sides]
    values = sorted(
        value for n in itertools.product(*ranges)
        if (value := sum(Fraction(k * k) / (a * a) for k, a in zip(n, sides))) <= bound
    )
    name = "box " + " x ".join(str(a) for a in sides)
    return Domain(name, len(sides), float(math.prod(sides)), tuple(values), float(bound), sides)


def right_isosceles_prism(leg: Fraction, height: Fraction | None, bound: Fraction) -> Domain:
    """The right isosceles triangle with the given legs, or the prism over it. The triangle has the
    eigenvalues (m^2 + n^2) / leg^2 for integers m >= n >= 0, each once."""
    leg = Fraction(leg)
    top = math.isqrt(int(bound * leg * leg)) + 2
    triangle = [Fraction(m * m + n * n) / (leg * leg) for m in range(top) for n in range(m + 1)]
    if height is None:
        values = sorted(v for v in triangle if v <= bound)
        return Domain(f"right isosceles triangle, legs {leg}", 2, float(leg * leg / 2), tuple(values), float(bound))
    height = Fraction(height)
    layers = [Fraction(k * k) / (height * height) for k in range(math.isqrt(int(bound * height * height)) + 2)]
    values = sorted(v + w for v in triangle for w in layers if v + w <= bound)
    name = f"prism of height {height} over the right isosceles triangle with legs {leg}"
    return Domain(name, 3, float(leg * leg / 2 * height), tuple(values), float(bound))


def spherical_bessel_derivative(order: int, x: float) -> float:
    previous, current = math.sin(x) / x, math.sin(x) / x ** 2 - math.cos(x) / x
    if order == 0:
        return -current
    for k in range(1, order):
        previous, current = current, (2 * k + 1) / x * current - previous
    return previous - (order + 1) / x * current


def unit_ball(bound_root: float) -> Domain:
    """The unit ball of R^3. Its eigenvalues are 0 and the squares of the positive zeros of the
    derivative of the spherical Bessel function j_l, each 2l + 1 times. Such a zero exceeds l."""
    roots = [(0.0, 1)]
    step = 0.002
    for order in range(int(bound_root) + 1):
        x = max(order, step)
        before = spherical_bessel_derivative(order, x)
        while x < bound_root:
            after = spherical_bessel_derivative(order, x + step)
            if before == 0 or (before < 0) != (after < 0):
                low, high = x, x + step
                for _ in range(60):
                    middle = (low + high) / 2
                    if (spherical_bessel_derivative(order, middle) < 0) == (before < 0):
                        low = middle
                    else:
                        high = middle
                if (low + high) / 2 <= bound_root:
                    roots.append(((low + high) / 2, 2 * order + 1))
            x, before = x + step, after
    values = sorted(root ** 2 / math.pi ** 2 for root, multiplicity in roots for _ in range(multiplicity))
    return Domain("unit ball of R^3", 3, ball_volume(3), tuple(values), (bound_root / math.pi) ** 2)


def disjoint_copies(domain: Domain, copies: int) -> Domain:
    """Not convex: the union of disjoint copies of a domain. It is the control for the growth lemma."""
    values = sorted(v for v in domain.spectrum for _ in range(copies))
    return Domain(f"{copies} disjoint copies of {domain.name}", domain.dimension, copies * domain.volume,
                  tuple(values), domain.bound)


# ---------------------------------------------------------------------------------------------
# The steps of the proof, as checks on a spectrum
# ---------------------------------------------------------------------------------------------

def count_below(domain: Domain, level) -> int:
    return bisect.bisect_left(domain.spectrum, level)


def count_up_to(domain: Domain, level) -> int:
    return bisect.bisect_right(domain.spectrum, level)


def weyl(domain: Domain, level) -> float:
    """C_W |Omega| lambda^(d/2) at lambda = pi^2 level."""
    return ball_volume(domain.dimension) * domain.volume * float(level) ** (domain.dimension / 2) / 2 ** domain.dimension


def ratio_for(domain: Domain):
    """u_d, exactly 1/144 in dimension 3 because j_{1/2,1} = pi."""
    return Fraction(1, 144) if domain.dimension == 3 else doubling_ratio(domain.dimension)


def riesz_violations(domain: Domain) -> list:
    """Levels where Kroeger's inequality sum (lambda - mu_j)_+ >= 2/(d+2) C_W |Omega| lambda^(1+d/2) fails."""
    d, bad, total = domain.dimension, [], 0
    levels = sorted(set(domain.spectrum)) + [domain.bound]
    for index, level in enumerate(levels):
        if index:
            total += float(level - levels[index - 1]) * count_below(domain, level)
        if total < 2 / (d + 2) * weyl(domain, level) * float(level) * (1 - 1e-12):
            bad.append(level)
    return bad


def doubling_violations(domain: Domain, constant) -> list:
    """Indices m >= 2 with mu_{2m} > constant * mu_m, among those the known part of the spectrum decides."""
    mu = domain.spectrum
    return [m for m in range(2, len(mu) // 2 + 1) if mu[2 * m - 1] > constant * mu[m - 1]]


def distribution_violations(domain: Domain) -> list:
    """Pairs (l, k) with 2 <= l <= k for which a bound of the distribution theorem fails:
    mu_k <= (4 j / pi)^2 (2 ceil(k / l) - 1)^2 mu_l, or
    mu_k >= (pi / (8 j))^2 ((k / (l - 1))^(1/d) - 1)^2 mu_l, or, for k = l + 1,
    mu_k <= (8 j / pi)^2 mu_l."""
    d, mu = domain.dimension, [float(x) for x in domain.spectrum]
    scale = 4 * first_zero(d) / math.pi
    bad = []
    for l in range(2, len(mu) + 1):
        low = mu[l - 1]
        for k in range(l, len(mu) + 1):
            upper = scale ** 2 * (2 * -(-k // l) - 1) ** 2 * low
            lower = ((k / (l - 1)) ** (1 / d) - 1) ** 2 * low / (2 * scale) ** 2
            consecutive = k == l + 1 and mu[k - 1] > (2 * scale) ** 2 * low * (1 + 1e-12)
            if mu[k - 1] > upper * (1 + 1e-12) or mu[k - 1] < lower * (1 - 1e-12) or consecutive:
                bad.append((l, k))
    return bad


def growth_violations(domain: Domain, ratio) -> list:
    """Eigenvalues x with N^-(ratio lambda) > max(1, N(lambda) / 2) for lambda just below pi^2 x."""
    return [x for x in sorted(set(domain.spectrum))
            if 2 * count_below(domain, ratio * x) > max(2, count_below(domain, x))]


def least_count_ratio(domain: Domain) -> float:
    """The least value of N(lambda) / (C_W |Omega| lambda^(d/2)) over the known part of the spectrum.
    It is approached as lambda increases to an eigenvalue."""
    return min(k / weyl(domain, x) for k, x in enumerate(domain.spectrum) if k and x > 0)


def packing_violations(domain: Domain) -> list:
    """For a box. Levels where a grid of points of the box at mutual distance >= 2 j / sqrt(lambda)
    has more points than there are eigenvalues up to lambda (this would contradict Filonov's lemma)."""
    zero, bad = first_zero(domain.dimension), []
    for x in sorted(set(domain.spectrum)):
        if x > 0:
            distance = 2 * zero / (math.pi * math.sqrt(x))
            points = math.prod(math.floor(float(a) / distance - 1e-9) + 1 for a in domain.sides)
            if points > count_up_to(domain, x):
                bad.append(x)
    return bad


def partition_violations(domain: Domain) -> list:
    """For a box. Levels where a partition into equal boxes of diameter <= pi / sqrt(lambda) has
    fewer pieces than there are eigenvalues below lambda (this would contradict Payne-Weinberger)."""
    bad = []
    for x in sorted(set(domain.spectrum)):
        if x > 0:
            side = 1 / math.sqrt(float(x) * domain.dimension)
            pieces = math.prod(math.ceil(float(a) / side + 1e-9) for a in domain.sides)
            if pieces < count_below(domain, x):
                bad.append(x)
    return bad


# ---------------------------------------------------------------------------------------------
# The geometric step: from M points at distance >= rho to 2M points at distance >= rho / 3
# ---------------------------------------------------------------------------------------------

def distance(p, q) -> float:
    return math.dist(p, q)


def is_separated(points, gap: float, tolerance: float = 1e-9) -> bool:
    return all(distance(p, q) >= gap - tolerance for p, q in itertools.combinations(points, 2))


def doubled_points(points, gap: float) -> list:
    """Each point, and the point at distance `gap` from it on the segment towards another point."""
    result = []
    for index, p in enumerate(points):
        target = points[(index + 1) % len(points)]
        length = distance(p, target)
        result.append(tuple(p))
        result.append(tuple(a + gap * (b - a) / length for a, b in zip(p, target)))
    return result


def random_polytope(rng: random.Random, dimension: int, faces: int):
    """Half-spaces n.x <= b around the origin: a bounded convex set once the cube |x_i| <= 2 is added."""
    planes = []
    for _ in range(faces):
        normal = [rng.gauss(0, 1) for _ in range(dimension)]
        size = math.hypot(*normal)
        planes.append(([c / size for c in normal], rng.uniform(0.3, 1.5)))
    for axis in range(dimension):
        for sign in (1.0, -1.0):
            planes.append(([sign if k == axis else 0.0 for k in range(dimension)], 2.0))
    return planes


def inside(planes, point, tolerance: float = 1e-9) -> bool:
    return all(sum(n * x for n, x in zip(normal, point)) <= offset + tolerance for normal, offset in planes)


def geometric_step_trials(seed: int, trials: int) -> tuple:
    """Random convex polytopes with a greedy rho-separated set: the doubled set stays in the polytope
    and is rho/3-separated. Returns the number of trials with at least two points, and of points made."""
    rng, used, made = random.Random(seed), 0, 0
    for _ in range(trials):
        dimension = rng.choice((2, 3))
        planes = random_polytope(rng, dimension, rng.randint(3, 9))
        rho = rng.uniform(0.2, 1.0)
        chosen = []
        for _ in range(400):
            point = tuple(rng.uniform(-2, 2) for _ in range(dimension))
            if inside(planes, point, 0.0) and all(distance(point, q) >= rho for q in chosen):
                chosen.append(point)
        if len(chosen) < 2:
            continue
        doubled = doubled_points(chosen, rho / 3)
        if not all(inside(planes, p) for p in doubled):
            fail("a doubled point left the convex polytope")
        if not is_separated(doubled, rho / 3):
            fail("the doubled points are closer than rho / 3")
        used, made = used + 1, made + len(doubled)
    return used, made


# ---------------------------------------------------------------------------------------------
# Filonov's lemma for a slab in R^3
# ---------------------------------------------------------------------------------------------

def slab_quotient(below: float, above: float, steps: int = 20000) -> float:
    """Rayleigh quotient, divided by pi^2, of the first Dirichlet eigenfunction of the unit ball of
    R^3 centred at the origin, restricted to the slab -below <= z <= above. The lemma says that it is
    at most 1 when the centre lies in the closed slab, that is when below >= 0 and above >= 0. It
    exceeds 1 for a half-space that misses the centre (below < 0 and above >= 1), because the
    boundary term of Green's formula is then positive."""
    def part(radius: float) -> float:
        return max(0.0, min(above, radius) - max(-below, -radius)) / (2 * radius)

    def energy(radius: float) -> float:
        angle = math.pi * radius
        return (math.pi * math.cos(angle) - math.sin(angle) / radius) ** 2 * part(radius)

    def mass(radius: float) -> float:
        return math.sin(math.pi * radius) ** 2 * part(radius)

    def simpson(function) -> float:
        width = 1 / steps
        total = function(1e-12) + function(1.0)
        for k in range(1, steps):
            total += (4 if k % 2 else 2) * function(k * width)
        return total * width / 3

    return simpson(energy) / (math.pi ** 2 * simpson(mass))


# ---------------------------------------------------------------------------------------------

def convex_domains() -> list:
    half, third = Fraction(1, 2), Fraction(1, 3)
    return [
        box((1, 1), Fraction(400)), box((1, Fraction(1, 7)), Fraction(900)), box((3, 2), Fraction(120)),
        box((1, Fraction(1, 40)), Fraction(2500)), right_isosceles_prism(1, None, Fraction(600)),
        box((1, 1, 1), Fraction(60)), box((1, half, third), Fraction(250)), box((1, 1, Fraction(1, 12)), Fraction(300)),
        box((1, Fraction(1, 9), Fraction(1, 10)), Fraction(1500)), box((5, 3, 2), Fraction(12)),
        right_isosceles_prism(1, Fraction(2, 3), Fraction(90)), unit_ball(13.0),
        box((1, 1, 1, 1), Fraction(20)), box((1, half, third, Fraction(1, 5)), Fraction(150)),
    ]


def main() -> int:
    zero_three = first_zero(3)
    if abs(zero_three - math.pi) > 1e-12 or abs(first_zero(2) - 2.404825557695773) > 1e-12:
        fail("the first Bessel zeros do not match pi (order 1/2) and 2.4048255577 (order 0)")
    if abs(gain(3) - 1 / 287) > 1e-15:
        fail("eps_3 is not 1/287")
    print("constants: d, j_{d/2-1,1}, u_d, eps_d, improved constant (1+eps_d) 2/(d+2), A_d")
    for d in range(2, 9):
        print(f"  {d}  {first_zero(d):.9f}  {doubling_ratio(d):.9f}  {gain(d):.9f}  "
              f"{(1 + gain(d)) * 2 / (d + 2):.9f}  {math.exp(log_single_eigenvalue_margin(d)):.4f}")
    for d in range(2, 200):
        margin, later = log_single_eigenvalue_margin(d), log_single_eigenvalue_margin(d + 2)
        step = math.log(4 * (d + 2) / (d + 4))
        if margin < math.log(2) - 1e-12 or later - margin < step - 1e-12:
            fail(f"the case of one eigenvalue fails in dimension {d}")
    print("case of one eigenvalue: A_d >= 2 and A_(d+2)/A_d >= 4(d+2)/(d+4) for 2 <= d < 200")
    width = Fraction(1, 10 ** 9)
    for d in range(2, MAX_FLOAT_DIMENSION + 1):
        zero = first_zero(d)
        if profile_sign(d, Fraction(zero) - width) != 1 or profile_sign(d, Fraction(zero) + width) != -1:
            fail(f"exact arithmetic does not confirm a sign change at the computed j_d in dimension {d}")
        if zero < math.pi * math.sqrt(d) / 2 or not 0 < gain(d) < 1 / (72 * d - 1) + 1e-15:
            fail(f"the bound j_d >= pi sqrt(d) / 2 or its consequence for eps_d fails in dimension {d}")
    print(f"first zeros: an exact sign change within 1e-9 of the computed j_d, and j_d >= pi sqrt(d)/2, "
          f"for 2 <= d <= {MAX_FLOAT_DIMENSION}")
    for d in range(2, 201):
        point = Fraction(math.ceil(math.pi * math.sqrt(d) / 2 * 10 ** 6), 10 ** 6)
        if profile_sign(d, point) != 1:
            fail(f"the profile is not positive at pi sqrt(d) / 2 in dimension {d}")
    print("bound from the cube: the profile is positive at pi sqrt(d)/2, in exact arithmetic, for 2 <= d <= 200")

    print("convex domains: eigenvalues used, least N / Weyl, least N / improved bound, largest mu_2m / mu_m")
    for domain in convex_domains():
        ratio, d = ratio_for(domain), domain.dimension
        if riesz_violations(domain):
            fail(f"{domain.name}: Kroeger's Riesz mean inequality fails")
        if doubling_violations(domain, 1 / ratio):
            fail(f"{domain.name}: the doubling inequality mu_2m <= mu_m / u_d fails")
        if growth_violations(domain, ratio):
            fail(f"{domain.name}: the growth lemma fails")
        if distribution_violations(domain):
            fail(f"{domain.name}: a bound of the distribution theorem fails")
        if domain.sides and (packing_violations(domain) or partition_violations(domain)):
            fail(f"{domain.name}: a packing or partition count contradicts the spectrum")
        least = least_count_ratio(domain)
        improved = least / ((1 + gain(d)) * 2 / (d + 2))
        if improved < 1:
            fail(f"{domain.name}: the theorem fails")
        mu = domain.spectrum
        worst = max(float(mu[2 * m - 1] / mu[m - 1]) for m in range(2, len(mu) // 2 + 1))
        print(f"  {domain.name}: {len(mu)}  {least:.4f}  {improved:.4f}  {worst:.3f}")

    needle = box((1, Fraction(1, 9), Fraction(1, 10)), Fraction(1500))
    if not doubling_violations(needle, 4):
        fail("control: the constant 4 in the doubling inequality should fail on a thin box")
    copies = disjoint_copies(box((1, 1, 1), Fraction(60)), 5)
    if not growth_violations(copies, ratio_for(copies)) or not doubling_violations(copies, 144):
        fail("control: the growth lemma should fail on a disjoint union")
    equal = Domain("made-up list: 0, then 3000 equal eigenvalues", 3, 1.0, (0.0,) + (1.0,) * 3000, 1.0)
    if not distribution_violations(copies) or (2, 3001) not in distribution_violations(equal):
        fail("control: the distribution bounds should fail on a disjoint union and on a made-up list")
    print("controls: constant 4 fails on a thin box; growth, doubling and distribution fail on 5 disjoint "
          "cubes; the lower distribution bound fails on a made-up list of 3000 equal eigenvalues")

    used, made = geometric_step_trials(seed=20261203, trials=300)
    collinear = doubled_points([(0.0, 0.0), (2.5, 0.0)], 1.0)
    if is_separated(collinear, 1.0) or not is_separated(doubled_points([(0.0, 0.0), (3.0, 0.0)], 1.0), 1.0):
        fail("control: distance 2.5 gaps should fail and distance 3 gaps should hold")
    print(f"geometric step: {made} points in {used} random convex polytopes stay inside and stay separated; "
          "control: two points at distance 2.5 gaps fail")

    inside_cases = [(2.0, 2.0), (0.0, 2.0), (0.3, 2.0), (0.05, 0.05), (0.5, 0.0), (0.9, 0.2), (0.0, 0.01)]
    values = [slab_quotient(below, above) for below, above in inside_cases]
    if abs(values[0] - 1) > 1e-6 or max(values) > 1 + 1e-6:
        fail("Filonov's lemma fails for a slab that contains the centre")
    outside = [slab_quotient(-0.2, 2.0), slab_quotient(-0.5, 2.0), slab_quotient(-0.8, 2.0)]
    if min(outside) <= 1:
        fail("control: for a half-space that misses the centre the quotient should exceed 1")
    print("Filonov's lemma, slabs in R^3: quotient / pi^2 with the centre inside: "
          + " ".join(f"{v:.4f}" for v in values) + "; half-spaces that miss the centre: "
          + " ".join(f"{v:.3f}" for v in outside))
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
