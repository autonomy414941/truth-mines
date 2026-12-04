"""Exact finite controls for the sector comparison. Run directly with Python 3."""

from fractions import Fraction
from itertools import product


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def signed_entry(values, index):
    turns, position = divmod(index, len(values))
    return (-1) ** turns * values[position]


def sector_counts():
    # Count the disjoint positive runs and check the two bounding signs.
    count = 0
    for size in range(3, 12):
        admitted = 0
        for bits in product((-1, 1), repeat=size):
            extended = bits + tuple(-entry for entry in bits)
            starts = [
                j for j in range(2 * size)
                if all(extended[(j + k) % (2 * size)] > 0 for k in range(1, size + 1))
            ]
            check(len(starts) <= 1, "overlapping run labels")
            admitted += len(starts)
            for j in starts:
                check(signed_entry(bits, j + 1) == -signed_entry(bits, j) == 1,
                      "incorrect ordered pair")
            count += 1
        check(admitted == 2 * size, "sector count")
    return count


def interpolation():
    # Laurent monomials in Z[z]/(z^n+1) encode both real first harmonics.
    count = 0
    for size in range(3, 26):
        for offset in range(2, size):
            for j in range(2 * size):
                # Multiply by z-z^{-1}, then subtract the two endpoint terms.
                terms = [
                    (1, j + offset + 1), (-1, j + offset - 1),
                    (-1, j + 1 + size - offset), (1, j + 1 - size + offset),
                    (-1, j + size + offset - 1), (1, j + size - offset + 1),
                ]
                coefficients = [0] * size
                for sign, exponent in terms:
                    turns, residue = divmod(exponent, size)
                    coefficients[residue] += sign * (1 if turns % 2 == 0 else -1)
                check(not any(coefficients), "sine interpolation residual")
                count += 1
    return count


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def three_normals():
    # In size three the single residual has squared norm exactly 2D.
    unit = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 0),
            (Fraction(3, 5), Fraction(4, 5), 0),
            (Fraction(2, 3), Fraction(-1, 3), Fraction(2, 3))]
    count = 0
    for u, v, w in product(unit, repeat=3):
        deficit = Fraction(3, 2) - dot(u, v) - dot(v, w) + dot(w, u)
        error = [a - b + c for a, b, c in zip(u, v, w)]
        check(dot(error, error) == 2 * deficit and deficit > 0, "three-normal identity")
        count += 1
    return count


def regular_and_failure_controls():
    # On a regular triple X_2=X_1-X_0. Compare the sectors and the event
    # independently on a rational grid, including ties at the threshold.
    count = 0
    for a, b, t in product(range(-8, 9), range(-8, 9), range(5)):
        triple = (a, b, b - a)
        pairs = sum(signed_entry(triple, j + 1) > t and -signed_entry(triple, j) > t
                    for j in range(6))
        check(pairs == int(min(map(abs, triple)) > t), "regular sector decomposition")
        count += 1

    # Independent axes admit a pair while its prescribed third coordinate fails.
    sample = (-2, 2, 0)
    check(-sample[0] > 1 and sample[1] > 1 and min(map(abs, sample)) == 0,
          "missing transverse failure control")
    check(sample[2] - sample[1] + sample[0] < -1, "failure not charged to residual")

    # Correlation-space convexity of the two-point tail cannot be used at all t.
    rho = Fraction(-1, 2)
    def log_derivative(t):
        return t ** 2 / (1 + rho) ** 2 + rho / (1 - rho ** 2)
    check(log_derivative(Fraction(1, 4)) < 0 < log_derivative(1),
          "change of curvature with threshold")

    # On the projective circle normalize its circumference to one.
    # Arc half-widths are 4/25 and all three unequal gaps exceed 8/25.
    half_width = Fraction(4, 25)
    gaps = tuple(Fraction(k, 1200) for k in (392, 399, 409))
    check(sum(gaps) == 1 and len(set(gaps)) == 3 and min(gaps) > 2 * half_width,
          "circle equality control")
    covered = sum(min(gap, 2 * half_width) for gap in gaps)
    check(covered == 3 * min(Fraction(1, 3), 2 * half_width), "circle maximizers tie")
    return count


def near_regular_controls():
    # Rotate the last normal of a regular triple out of its plane.
    # The cosines and squared norms are rational even though planar coordinates
    # use sqrt(3). The last test reaches a deficit smaller than 2^-4000.
    for bits in (5, 13, 51, 201, 2002):
        slope = Fraction(1, 2 ** bits)
        cosine = (1 - slope ** 2) / (1 + slope ** 2)
        height = 2 * slope / (1 + slope ** 2)
        adjacent = (Fraction(1, 2), cosine / 2, cosine / 2)
        deficit = Fraction(3, 2) - sum(adjacent)
        check(cosine ** 2 + height ** 2 == 1, "rotated unit normal")
        check((1 - cosine) ** 2 + height ** 2 == 2 * deficit, "scaled residual")
        check(0 < deficit < Fraction(1, 96), "local neighbourhood")
    check(deficit < Fraction(1, 2 ** 4000), "very small positive deficit")

    # The two uniform ratio bounds from the proof, with pi*sin(pi/3)<4.
    k, multiplicity = 6, 6
    a_squared = Fraction(1, 4)
    d_zero = Fraction(1, 96)
    check(k * d_zero <= a_squared / 4, "moment neighbourhood")
    check(1 / (4 * k * d_zero) >= 2, "tail neighbourhood")
    tail_ratio = Fraction(4 * k * multiplicity * 4, 32 ** 2)
    moment_ratio = 4 * multiplicity * (k / a_squared) / 2 ** (12 - 2)
    check(tail_ratio == moment_ratio == Fraction(9, 16), "uniform error to gain")
    return 5


if __name__ == "__main__":
    print("Sign patterns:", sector_counts())
    print("Exact interpolation identities:", interpolation())
    print("Unit-normal triples:", three_normals())
    print("Regular planar samples:", regular_and_failure_controls())
    print("Near-regular rational tilts:", near_regular_controls())
    print("Transverse failure, curvature change and circle equality controls passed.")
