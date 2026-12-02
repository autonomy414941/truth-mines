"""Check the numerical implications of the finite-poset balance proof exactly."""

from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import combinations
from math import factorial


@dataclass(frozen=True)
class Parameters:
    deficit: Fraction = Fraction(1, 12)
    largest_gap: int = 10**12
    cutoff_divisor: int = 2000
    rank_sd: int = 10**18
    mark_sd: int = 10**19
    atom: Fraction = Fraction(1, 10**21)
    atom_radius: int = 10**32
    ratio_scale: int = 10**47
    mark_spacing: int = 10**86
    min_slope: Fraction = Fraction(1, 10**4)
    max_marks: int = 10**74
    rectangle_size: int = 10**189
    range_exponent: int = 380
    increment_exponent: int = 385


def bounds(p):
    t, gap, divisor = p.deficit, p.largest_gap, p.cutoff_divisor
    sd, a, radius = p.mark_sd, p.atom, p.atom_radius
    scale, spacing, slope = p.ratio_scale, p.mark_spacing, p.min_slope
    size = p.rectangle_size

    # The series through 1/3!, plus a geometric majorant starting at 1/4!.
    e_upper = sum(Fraction(1, factorial(k)) for k in range(4))
    e_upper += Fraction(1, factorial(4)) / (1 - Fraction(1, 5))
    yield "deficit below e inverse", Fraction(7, 25) + t < 1 / e_upper
    yield "integer shell separation", 3 <= (24 * t) ** 2
    yield "cutoff floor", gap >= 2 * divisor
    # Each shell contains at most 1+24G heights. The two tails cost at most 100G.
    tail_constant = 3 * factorial(12) / t**12
    event_error = 100 * tail_constant * (2 * divisor) ** 5 / gap**4
    yield "cut event retains its mean gap", event_error < t**2 / (4 + t**2)
    yield "antichain span", Fraction(128, divisor) < t
    yield "discrete rank standard deviation", 16**2 * 3 * e_upper * gap**2 < p.rank_sd**2 * t**6

    strip = 8 / a
    yield "integral mass strip", strip.denominator == 1 and scale > strip
    yield "adjacent mass ratios", (2 * strip + 2) * 4 * strip <= scale
    yield "mass sum", Fraction(4, 3) / (strip + 1) <= a / 4
    yield "Chebyshev atom", a * (4 * sd + 1) < Fraction(3, 4)
    yield "localization", radius > 2 * sd and 16 * sd**2 < a * (radius - 2 * sd)**2
    yield "integer left cut", size >= 20 and 32 * (Fraction(1, 4) - Fraction(1, size)) > 4

    # N >= 256M/a and M >= 1, for a low atom in the large-aspect case.
    yield "free-chain atom", 128 - a - 1 > 1
    yield "suffix atom", Fraction(32, 256) < Fraction(1, 4)
    yield "upper endpoint margin", 20 * radius <= size
    yield "lower endpoint margin", 4 * (4 * sd + radius + 1) <= size
    yield "positive slope", (1 - a / 16) / 2560 - Fraction(4 * sd, spacing) >= slope
    yield "slope upper tail", Fraction(radius, spacing) < 1 / a
    yield "interior cuts", slope * spacing - radius > scale and spacing > 1
    displacement = radius / (slope * spacing)
    yield "positive denominators", displacement < 1
    if displacement < 1 and spacing > 1:
        gain = 1 + Fraction(1, 8 * scale)
        rounding = (1 + displacement) / ((1 - displacement) * (1 - Fraction(1, spacing)))
        yield "rounded slope amplification", gain * rounding <= 1 + Fraction(1, scale)
    yield "middle atom contradiction", a / 4 + 2 * a / 16 < a
    yield "mark count", 2 + 24 * scale / (a * slope) < p.max_marks
    yield "packing", 4096 * spacing * p.max_marks / a < size

    degree = 10**p.range_exponent
    yield "middle half of rectangle", degree >= (2 * size)**2
    yield "variance transfer contradiction", sd**2 > 8 * p.rank_sd**2
    yield "bounded-range loss", 3 * (p.range_exponent + 1) * (degree + 1) + 2 < 10**p.increment_exponent
    yield "high-balance alternative", Fraction(223, 100)**2 < 5 and Fraction(278, 1000) < Fraction(7, 25)
    # 3^3 > 10. All exponent comparisons fit in ordinary integers.
    old_exponent = 16 * 10**18
    yield "September witness", 3**3 > 10 and old_exponent > 3 * (p.increment_exponent * 10**16 + 1)


def check_terminal_cut():
    """Count shuffles with the last X before the Nth Y, retaining the fixed Y."""
    checked = 0
    for m in range(1, 6):
        for n in range(1, 6):
            # The terminal Y is fixed. Choose X slots in the free prefix.
            choices = list(combinations(range(m + n - 1), m))
            for index in range(m):
                mean = Fraction(sum(slots[index] - index for slots in choices), len(choices))
                expected = Fraction((index + 1) * (n - 1), m + 1)
                if mean != expected:
                    raise AssertionError((m, n, index, mean, expected))
                if mean == Fraction((index + 1) * n, m + 1):
                    raise AssertionError("terminal-cut control accepted an extra free Y")
                checked += 1
    print(f"{checked} conditional shuffle means verified and extra-endpoint controls rejected")


def check_dependent_reversals():
    """A singleton can occupy each of four slots of a three-element chain."""
    extensions = ["abc"[:k] + "x" + "abc"[k:] for k in range(4)]
    # Expected-height order a,b,x,c breaks the tie between b and x.
    signed_reversals = []
    offsets = []
    for word in extensions:
        rank = word.index("x")
        signed_reversals.append((
            int(word.index("c") < rank),
            -int(word.index("a") > rank),
            -int(word.index("b") > rank),
        ))
        offsets.append(rank - 2)
    if [sum(row) for row in signed_reversals] != offsets:
        raise AssertionError("signed reversals did not reconstruct the rank")

    def variance(values):
        mean = Fraction(sum(values), len(values))
        return sum((value - mean)**2 for value in values) / len(values)

    rank_variance = variance(offsets)
    independent_sum = sum(variance(column) for column in zip(*signed_reversals))
    if (rank_variance, independent_sum) != (Fraction(5, 4), Fraction(5, 8)):
        raise AssertionError("dependent-rank control")
    print("signed rank decomposition verified; independence underestimates variance")


def main():
    check_terminal_cut()
    check_dependent_reversals()
    baseline = Parameters()
    results = dict(bounds(baseline))
    failures = [name for name, ok in results.items() if not ok]
    if failures:
        raise AssertionError(failures)
    print(f"{len(results)} exact numerical implications passed")

    changes = [
        ("deficit", Fraction(1, 10), "deficit below e inverse"),
        ("largest_gap", 10**10, "cut event retains its mean gap"),
        ("cutoff_divisor", 1000, "antichain span"),
        ("rank_sd", 10**15, "discrete rank standard deviation"),
        ("ratio_scale", 10**42, "adjacent mass ratios"),
        ("atom", Fraction(1, 10**19), "Chebyshev atom"),
        ("atom_radius", 10**29, "localization"),
        ("mark_spacing", 10**83, "rounded slope amplification"),
        ("min_slope", Fraction(1, 1000), "positive slope"),
        ("max_marks", 10**73, "mark count"),
        ("rectangle_size", 10**180, "packing"),
        ("range_exponent", 378, "middle half of rectangle"),
        ("mark_sd", 10**18, "variance transfer contradiction"),
        ("increment_exponent", 383, "bounded-range loss"),
    ]
    for field, value, target in changes:
        changed = dict(bounds(replace(baseline, **{field: value})))
        if changed.get(target) is not False:
            raise AssertionError(f"negative control did not fail at {target}: {field}={value}")
    print(f"{len(changes)} negative controls rejected at their designated inequalities")


if __name__ == "__main__":
    main()
