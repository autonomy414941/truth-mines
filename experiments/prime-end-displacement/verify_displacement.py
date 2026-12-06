"""Exact finite checks for packing, spirals, the maximal estimate, minorants and modulus."""

from fractions import Fraction
from itertools import combinations_with_replacement, pairwise, product


def valid_packing(left, budget, centers):
    """Check slab containment, disjoint interiors and the area charge."""
    if not centers or centers[0] - budget < left or centers[-1] + budget > 2 * left:
        return False
    if any(b - a < 2 * budget for a, b in pairwise(centers)):
        return False
    # One unit of squared physical displacement costs at least 1 / budget
    # after absorbing the absolute constant in the tube estimate.
    return Fraction(len(centers), budget) >= Fraction(left, 6 * budget**2)


def radius(angle, power):
    return 1 + Fraction(1, (power - 1) * angle ** (power - 1))


def strip_time(angle, power):
    return Fraction(angle ** (power + 1), power + 1)


def separated_turns(angle, power, half_width):
    # Measure angles in units of a quarter-turn. Compare radial intervals
    # at consecutive passages through exactly the same argument.
    first_inner = radius(angle + half_width, power)
    next_outer = radius(angle + 4 - half_width, power)
    return first_inner > next_outer


def half_turn_bound(angle, power, shift):
    # For unit angular speed 1 / b(t), integrate v**power over a half-turn.
    advance = strip_time(angle + shift, power) - strip_time(angle, power)
    return 2 * angle**power <= advance <= 2 * (angle + 2) ** power


def maximal_value(profile, center):
    """Exact centered maximal average of a nonnegative zero-extended profile."""
    total = 0
    best = Fraction(0)
    last_radius = max(abs(center), abs(center - (len(profile) - 1)))
    for radius in range(last_radius + 1):
        left, right = center - radius, center + radius
        if 0 <= left < len(profile):
            total += profile[left]
        if left != right and 0 <= right < len(profile):
            total += profile[right]
        best = max(best, Fraction(total, 2 * radius + 1))
    return best


def valid_maximal_energy(values, profile):
    return sum(value**2 for value in values) <= 24 * sum(value**2 for value in profile)


def valid_dyadic_minorant(profile, minorant):
    if any(value < 1 or value > bound for value, bound in zip(minorant, profile)):
        return False
    if any(right < left or right > 2 * left for left, right in pairwise(minorant)):
        return False

    def reciprocal_cost(values):
        return sum(Fraction(2**k, value**2) for k, value in enumerate(values))

    return reciprocal_cost(minorant) <= 2 * reciprocal_cost(profile)


def valid_annular_bounds(widths, stretches, distortions):
    """Compute modulus directly for a radial map affine in log radius per annulus."""
    modulus = sum(widths)
    image = sum(width * stretch for width, stretch in zip(widths, stretches))
    excess = sum(width * (ratio - 1) for width, ratio in zip(widths, distortions))
    energy = sum(width * (ratio - 1)**2 for width, ratio in zip(widths, distortions))
    return (Fraction(modulus**2, modulus + excess) <= image <= modulus + excess
            and excess**2 <= modulus * energy)


def require(value, description):
    if not value:
        raise ValueError(description)


def main():
    packings = 0
    for exponent in range(5, 13):
        left = 2**exponent
        for budget in range(2, left // 8 + 1):
            centers = range(left + budget, 2 * left - budget + 1, 3 * budget)
            require(valid_packing(left, budget, centers), "dyadic packing")
            packings += 1

    require(not valid_packing(64, 4, [68, 74, 86]), "overlapping balls accepted")
    require(not valid_packing(64, 4, [64, 76, 88]), "escaping ball accepted")
    require(not valid_packing(128, 4, [132]), "insufficient packing accepted")

    profiles = 0
    for power in range(2, 7):
        for denominator in (1, 3, 8):
            for step in range(30):
                angle = 8 + Fraction(step, denominator)
                require(separated_turns(angle, power, 1), "intersecting spiral turns")
                require(half_turn_bound(angle, power, 2), "incorrect half-turn cost")
                profiles += 1

    require(not separated_turns(8, 3, 3), "folded strip accepted")
    require(not half_turn_bound(8, 3, 0), "stationary angle accepted")
    for center in range(-12, 13):
        require(maximal_value((1,), center) == Fraction(1, 2 * abs(center) + 1),
                "incorrect impulse response")
    maximal_cases = 0
    for profile in product((0, 1, 3), repeat=4):
        values = [maximal_value(profile, n) for n in range(-6, 10)]
        require(valid_maximal_energy(values, profile),
                "maximal energy bound")
        maximal_cases += 1
    # With the averaging denominator omitted a unit impulse costs one at every center.
    require(not valid_maximal_energy([1] * 25, (1,)), "unnormalized sums accepted")
    minorant_cases = 0
    for profile in combinations_with_replacement((1, 2, 3, 8, 64), 6):
        minorant = [min(2**(j - k) * profile[k] for k in range(j + 1))
                    for j in range(len(profile))]
        require(valid_dyadic_minorant(profile, minorant), "dyadic minorant bound")
        minorant_cases += 1
    require(not valid_dyadic_minorant((1, 64), (1, 64)), "uncorrected jump accepted")
    annular_cases = 0
    for stretches in product((Fraction(1, 3), Fraction(2, 3), 1, Fraction(5, 2)), repeat=3):
        ratios = [max(stretch, Fraction(1, stretch)) for stretch in stretches]
        require(valid_annular_bounds((2, 3, 7), stretches, ratios), "annular modulus bounds")
        annular_cases += 1
    require(not valid_annular_bounds((1,), (Fraction(1, 3),), (1,)),
            "unrecorded radial contraction accepted")
    print(f"PASS {packings} dyadic packings, {profiles} rational spiral profiles, "
          f"{maximal_cases} maximal-function profiles, {minorant_cases} monotone profiles, "
          f"{annular_cases} annular models, 8 negative controls")


if __name__ == "__main__":
    main()
