"""Exact controls for the log-energy calculation, the column coupling and the DFT."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def multiply(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def norm2(z):
    return z[0] ** 2 + z[1] ** 2


ROOTS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def energy_controls():
    # In the m-th Fourier mode of log chord, the mean of exp(2*pi*i*m*x)
    # on [a/4,b/4] is (i^(m*b)-i^(m*a))/((b-a)/4 * 2*pi*i*m).
    # Remove the common denominator 2*pi*i*m and sum over actual point pairs.
    checks = 0
    for cuts in product((False, True), repeat=3):
        ends = [0] + [j for j, cut in enumerate(cuts, 1) if cut] + [4]
        for m in range(1, 9):
            for multiplicity in (1, 2):
                factors = []
                for a, b in zip(ends, ends[1:]):
                    left, right = ROOTS[m*a % 4], ROOTS[m*b % 4]
                    factor = tuple(F(4*(y-x), b-a) for x, y in zip(left, right))
                    factors.extend([factor] * ((b-a)*multiplicity))
                off_diagonal = sum(x*u + y*v for i, (x, y) in enumerate(factors)
                                   for j, (u, v) in enumerate(factors) if i != j)
                correction = -sum(norm2(z) for z in factors)
                check(off_diagonal == correction, "stratified log-chord Fourier mode")
                if ends == [0, 2, 4] and m % 2:
                    check(correction == -16*len(factors), "half-circle odd mode")
                    check(off_diagonal != 0, "including self-pairs loses the correction")
                checks += 1
    # On a semicircle, the odd modes give h_jj = -4/pi^2 * (1-2^-3)*zeta(3).
    check(4 * (1-F(1, 8)) == F(7, 2), "semicircle zeta coefficient")
    return checks


def occupancy_controls():
    count = 0
    for sizes in ((1, 2), (1, 3), (2, 2, 1)):
        n = sum(sizes)
        total = mean_replacements = F()
        for labels in product(range(len(sizes)), repeat=n):
            probability = F(1)
            for j in labels:
                probability *= F(sizes[j], n)
            delta = [labels.count(j) - k for j, k in enumerate(sizes)]
            removed = sum(max(x, 0) for x in delta)
            check(2*removed == sum(map(abs, delta)), "binomial top-up coupling")
            mean_replacements += probability * removed
            total += probability
        # E[(B-k)_+] = k*(1-k/n)*P(B=k), by binomial telescoping.
        binomial_excess = F()
        for k in sizes:
            p = F(k, n)
            mass_at_mean = comb(n, k) * p**k * (1-p)**(n-k)
            binomial_excess += k*(1-p)*mass_at_mean
        check(total == 1 and mean_replacements == binomial_excess, "mean replacement count")
        count += 1
    return count


def spectrum_controls():
    # Grid columns are orthonormal, so row eigenvalues are their occupancies.
    signs = set()
    for labels in combinations_with_replacement(range(4), 5):
        old = [labels.count(j) for j in range(4)]
        for remove in set(labels):
            for insert in range(4):
                new = old.copy()
                new[remove] -= 1
                new[insert] += 1
                for threshold in range(1, 7):
                    change = sum(x >= threshold for x in new) - sum(x >= threshold for x in old)
                    check(abs(change) <= 1, "one-column threshold interlacing")
                    signs.add(change)
    check(signs == {-1, 0, 1}, "sharp replacement cases")
    # For phases on the rational unit circle, check the actual DFT projector
    # overlaps with the geometric quotient, including the removable singularity.
    z_values = [(F(3, 5), F(4, 5)), (F(-5, 13), F(12, 13)), *ROOTS]
    for z in z_values:
        weights = []
        for j in range(4):
            w = multiply(z, ROOTS[-j % 4])
            powers = [(1, 0)]
            for _ in range(4):
                powers.append(multiply(powers[-1], w))
            direct = F(norm2(tuple(map(sum, zip(*powers[:4])))), 16)
            difference = norm2((1-w[0], w[1]))
            quotient = F(norm2((1-powers[4][0], powers[4][1])), 16*difference) if difference else 1
            check(direct == quotient, "geometric projection coefficient")
            weights.append(direct)
        check(sum(weights) == 1, "orthogonal Fourier projection")


def classification_controls():
    # The cut maximizing mass surplus may include all singular mass at zero length.
    # Compare exhaustive cuts with specified row and column zero masses.
    cases = (
        (F(1, 2), [1, 1], 0, (F(1, 2), 0)),
        (F(1), [1, 1], 0, (0, 0)),
        (F(3), [1, 1], 0, (0, F(2, 3))),
        (F(1), [2, 0], 0, (F(1, 2), F(1, 2))),
        (F(3, 2), [0, 0], 1, (1, 1)),
        (F(2), [F(5, 4), F(1, 4)], F(1, 4), (F(1, 4), F(5, 8))),
    )
    for c, density, singular, expected in cases:
        width = F(1, len(density))
        check(sum(density)*width + singular == 1, "phase law normalization")
        largest = max(c*singular + sum((c*f-1)*width for f, take in zip(density, cut) if take)
                      for cut in product((False, True), repeat=len(density)))
        overlap = sum(min(c*f, 1)*width for f in density)
        check(c-largest == overlap, "cut duality")
        check((1-overlap, largest/c) == expected, "row and column zero masses")
        if density == [2, 0]:
            check(largest/c > max(0, 1-1/c), "dimensional deficit misses half-arc excess")
        if singular and any(density):
            check(largest > c*singular, "mixed law has additional absolutely continuous excess")


if __name__ == "__main__":
    modes = energy_controls()
    laws = occupancy_controls()
    spectrum_controls()
    classification_controls()
    print(f"PASS: {modes} log-energy Fourier identities, {laws} exact coupling means, "
          "one-column interlacing, Fourier projections and six phase laws")
