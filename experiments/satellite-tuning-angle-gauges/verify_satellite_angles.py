"""Exact finite checks of satellite angular coding, critical pressure and cusp weights."""

from fractions import Fraction
from math import gcd, isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def words(p, q):
    # Sum Douady's unreduced slope count over one period of denominators.
    lower = p + sum(((j * p - 1) // q) << (q - j) for j in range(1, q + 1))
    return tuple(format(k, f"0{q}b") for k in (lower, lower + 1))


def rotation_pair(p, q):
    # Independent construction via the gap of one unit in the rotation orbit.
    word = "".join(str((j + 1) * p // q - j * p // q) for j in range(q))
    rotations = sorted(word[j:] + word[:j] for j in range(q))
    return [(a, b) for a, b in zip(rotations, rotations[1:]) if int(b, 2) - int(a, 2) == 1]


def tune(parent, child):
    return tuple("".join(parent[int(bit)] for bit in word) for word in child)


def periodic(word):
    return Fraction(int(word, 2), (1 << len(word)) - 1)


def check_wakes():
    letters = [(p, q) for q in range(2, 15) for p in range(1, q) if gcd(p, q) == 1]
    for p, q in letters:
        require(rotation_pair(p, q) == [words(p, q)], f"rotation orbit for {p}/{q}")
    parents = [("0", "1"), words(1, 2), words(2, 5), tune(words(2, 5), words(1, 3))]
    for parent in parents:
        period = len(parent[0])
        left, right = map(periodic, parent)
        children = []
        for p, q in letters:
            child = tune(parent, words(p, q))
            lo, hi = map(periodic, child)
            require(left < lo < hi < right, "strict nesting")
            for word, endpoint in zip(child, (lo, hi)):
                scaled = endpoint * (1 << (q * period))
                require(int(word, 2) <= scaled < int(word, 2) + 1, "dyadic prefix")
            if p == 1:
                require(all(w.startswith(parent[0] * (q - 2)) for w in child), "cusp cluster")
                require(not child[1].startswith(parent[0] * (q - 1)), "excess cusp prefix")
            if p == q - 1:
                require(all(w.startswith(parent[1] * (q - 2)) for w in child), "reflected cusp cluster")
                require(not child[0].startswith(parent[1] * (q - 1)), "excess reflected prefix")
            children.append((Fraction(p, q), lo, hi, q))
        children.sort()
        for (_, _, hi, q), (_, lo, _, r) in zip(children, children[1:]):
            require(lo - hi > Fraction(1, 1 << (2 * period * max(q, r))), "sibling separation")

    doubled = tune(words(1, 2), words(1, 2))
    lower, upper = map(periodic, doubled)
    require((lower, upper) == (Fraction(2, 5), Fraction(3, 5)), "double basilica")
    require(upper - lower > Fraction(1, 1 << len(doubled[0])), "whole-wake control")
    print(f"Exact characteristic pairs for {len(letters)} rotations, four parent substitutions, "
          "sibling gaps, and cusp and whole-wake controls passed.")


def inverse_power(n, exponent):
    # Enclose n^(-a/b) between neighboring rationals with fixed denominator.
    scale = 10**9
    a, b = exponent.numerator, exponent.denominator
    target = scale**b
    factor = n**a
    lo, hi = 0, scale + 1
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**b * factor <= target:
            lo = mid
        else:
            hi = mid
    return Fraction(lo, scale), Fraction(hi, scale)


def zeta_difference(s):
    # zeta(s-1)-2*zeta(s) has tail (x-2)x^-s, decreasing after the cutoff.
    cutoff = 64
    lo = hi = Fraction(-1)
    for n in range(3, cutoff + 1):
        lower, upper = inverse_power(n, s)
        lo += (n - 2) * lower
        hi += (n - 2) * upper
    for lower_bound, start in ((True, cutoff + 1), (False, cutoff)):
        coefficient = start**2 / (s - 2) - 2 * start / (s - 1)
        lower, upper = inverse_power(start, s)
        if lower_bound:
            lo += coefficient * lower
        else:
            hi += coefficient * upper
    return lo, hi


def check_pressure():
    lower = zeta_difference(Fraction(247, 100))
    upper = zeta_difference(Fraction(248, 100))
    require(lower[0] > 0 and upper[1] < 0, "pressure bracket")
    # Dropping reduced-slope multiplicities changes the pressure sign at the lower endpoint.
    cutoff = 64
    one_letter_upper = sum(Fraction(1, q * q) for q in range(2, cutoff + 1)) + Fraction(1, cutoff)
    require(one_letter_upper < 1, "unit-multiplicity pressure stays below one")
    print("Integral tails and rational powers certify 2.47 < sigma < 2.48.")


def check_coprime_windows():
    # Count reduced slopes in rectangles by exact gcd strata, then independently by enumeration.
    for b in (9, 25, 49, 81):
        for height in (1, isqrt(b), b):
            exact = {}
            unrestricted = b * height
            for k in range(height, 0, -1):
                multiples = ((2 * b - 1) // k - (b - 1) // k) * (height // k)
                exact[k] = multiples - sum(exact[m] for m in range(2 * k, height + 1, k))
            direct = sum(gcd(p, q) == 1 for q in range(b, 2 * b) for p in range(1, height + 1))
            require(exact[1] == direct, "coprime rectangle")
            require(4 * direct > unrestricted, "positive reduced-slope density")
            if height > 1:
                require(direct < unrestricted, "unreduced-slope control")
    print("Coprime windows agree by divisor inversion and enumeration, including numerator one.")


def check_growth():
    # At a=2 the last-denominator transfer ratio is q * sum r^(-3/2).
    for q in (6, 12, 24):
        start = q * q
        cumulative = Fraction(0)
        for r in range(start, 9 * start):
            ceiling_root = 1 + isqrt(r - 1)
            cumulative += Fraction(q, r * ceiling_root)
        require(cumulative > 1, "critical weight expansion")
        one_band_upper = sum(Fraction(q, r * isqrt(r)) for r in range(start, 2 * start))
        require(one_band_upper < 1, "narrow-window control")
    print("Quadratic-growth critical weights expand on the wide window and contract on the narrow one.")


if __name__ == "__main__":
    check_wakes()
    check_pressure()
    check_coprime_windows()
    check_growth()
