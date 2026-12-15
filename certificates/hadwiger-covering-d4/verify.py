"""Exact arithmetic for the projected boundary net in dimension five."""
import argparse
from fractions import Fraction
from math import ceil, factorial, isqrt

DIMENSION = 5
DELTA = Fraction(77, 625)
RADIUS = 1 - DELTA - Fraction(1, 10**7)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def squared_volume_ratio():
    """Square of Ball's volume bound divided by the squared cell volume."""
    n = DIMENSION
    m = n + 1
    volume_squared = Fraction(n**n * m**m, factorial(n)**2)
    lattice_radius_squared = Fraction(m**2 - 1, 12 * m)
    return volume_squared * m * lattice_radius_squared**n


def shell_count(delta):
    n = DIMENSION
    shell = ((1 + delta)**n - (1 - delta)**n) / delta**n
    squared = squared_volume_ratio() * shell**2
    count = isqrt(squared.numerator // squared.denominator)
    require(count**2 <= squared < (count + 1)**2, "integer square root bracket")
    return count


def remaining_counts(size, radius):
    fraction_covered = (radius / (1 + radius))**DIMENSION
    counts = [size]
    while counts[-1]:
        previous = counts[-1]
        counts.append(previous - ceil(previous * fraction_covered))
    return counts


def main(claim_steps=496, eps=Fraction(1, 10**7)):
    radius = 1 - DELTA - eps
    require(0 < radius < 1 - DELTA, "strict shrink")
    require(squared_volume_ratio() == Fraction(6565234375, 3981312), "squared volume ratio")
    scale_centers = Fraction(1, 8)
    full_body_scale = 1 - scale_centers * (1 - radius - DELTA)
    require(full_body_scale == 1 - scale_centers * eps, "full body scale")
    require(scale_centers * (1 + DIMENSION + radius) < full_body_scale < 1, "scale containment")
    size = shell_count(DELTA)
    require(size == 1816252, "boundary net size")
    counts = remaining_counts(size, radius)
    require(len(counts) - 1 == claim_steps, "greedy steps")
    if eps == Fraction(1, 10**7):
        require([counts[i] for i in (100, 200, 300, 400, 495, 496)] == [
            191305, 20130, 2100, 201, 1, 0
        ], "greedy step checkpoints")
    # Evaluate the earlier published formula (8) at delta = 1/27.
    # exp(4.7005) > 110 by a positive partial sum of its Taylor series.
    parameter = Fraction(1, 27)
    ratio = (2 - 2 * parameter) / (1 - 2 * parameter)
    argument = 4 / parameter + 2
    require((ratio, argument) == (Fraction(52, 25), 110), "published ratio and argument")
    log_upper = Fraction(47005, 10000)
    require(sum(log_upper**i / factorial(i) for i in range(21)) > argument, "log upper bound")
    require(1 + ceil(5 * ratio**5 * log_upper) == 917, "published bound comparison")
    print(f"Boundary net <= {size}; greedy steps = {len(counts) - 1}; H_5 <= {claim_steps}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--claim-steps", type=int, default=496)
    parser.add_argument("--eps", default="1/10000000")
    args = parser.parse_args()
    main(claim_steps=args.claim_steps, eps=Fraction(args.eps))
