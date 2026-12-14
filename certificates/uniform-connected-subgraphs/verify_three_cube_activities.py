"""Check the three-activity case for the skew edge pair of the cube."""

from functools import cache
from itertools import permutations
from math import comb, isqrt

from verify_cube_forests import EDGES, certify_homogeneous_parts, rayleigh_coefficients


def partitions(width):
    full = (1 << width) - 1
    for first in range(1, full, 2):
        remaining = full ^ first
        least = remaining & -remaining
        rest = remaining ^ least
        if not rest:
            continue
        subset = (rest - 1) & rest
        while True:
            second = least | subset
            yield first, second, remaining ^ second
            if not subset:
                break
            subset = (subset - 1) & rest


def specialized_parts(parts, width):
    terms = []
    for degree, coefficients in enumerate(parts):
        if min(coefficients) >= 0:
            continue
        for code, coefficient in enumerate(coefficients):
            if not coefficient:
                continue
            digits = [code // 3**i % 3 for i in range(width)]
            single = sum(1 << i for i, digit in enumerate(digits) if digit == 1)
            double = sum(1 << i for i, digit in enumerate(digits) if digit == 2)
            terms.append((degree, coefficient, single, double))

    stride = len(parts)
    degree_stride = stride**2
    offsets = [degree_stride * degree for degree, _, _, _ in terms]
    weights = [coefficient for _, coefficient, _, _ in terms]
    powers = [
        bytes((mask & single).bit_count() + 2 * (mask & double).bit_count()
              for _, _, single, double in terms)
        for mask in range(1 << width)
    ]
    degrees = sorted({degree for degree, _, _, _ in terms})
    for groups in partitions(width):
        _, second, third = groups
        coefficients = [0] * (stride * degree_stride)
        for offset, weight, b, c in zip(offsets, weights, powers[second], powers[third]):
            coefficients[offset + stride * b + c] += weight
        yield {
            degree: {
                (degree - b - c, b, c): coefficients[degree_stride * degree + stride * b + c]
                for b in range(degree + 1)
                for c in range(degree + 1 - b)
                if coefficients[degree_stride * degree + stride * b + c]
            }
            for degree in degrees
        }


@cache
def shift_monomial(middle, largest):
    # With (a,b,c) = (a,a+t,a+t+u), expand in u first, then in t.
    return tuple(
        ((t, u), comb(largest, u) * comb(middle + largest - u, t))
        for u in range(largest + 1)
        for t in range(middle + largest - u + 1)
    )


def shifted_coefficients(polynomial, middle, largest):
    result = {}
    for powers, coefficient in polynomial.items():
        for term, factor in shift_monomial(powers[middle], powers[largest]):
            result[term] = result.get(term, 0) + factor * coefficient
    return result


def certify_by_midpoints(coefficients):
    # Integer budgets allow fractional shares of the original coefficients.
    scale = 1024
    available = {power: scale * c for power, c in coefficients.items() if c > 0}
    demands = {power: -scale * c for power, c in coefficients.items() if c < 0}
    pairs = {
        (t, u): [
            (p, q) for p in available
            if p < (q := (2 * t - p[0], 2 * u - p[1])) and q in available
        ]
        for t, u in demands
    }
    for term in sorted(demands, key=lambda power: (len(pairs[power]), -demands[power])):
        remaining = demands[term]
        while remaining:
            pair = max(pairs[term], key=lambda pair: available[pair[0]] * available[pair[1]],
                       default=None)
            if pair is None:
                return False
            p, q = pair
            a, b = available[p], available[q]
            if not a or not b:
                return False
            if 4 * a * b <= remaining**2:
                used_a, used_b = a, b
                covered = isqrt(4 * a * b)
            else:
                used_a = max(1, min(a, isqrt(remaining**2 * a // (4 * b))))
                used_b = (remaining**2 + 4 * used_a - 1) // (4 * used_a)
                if used_b > b:
                    used_b = b
                    used_a = (remaining**2 + 4 * used_b - 1) // (4 * used_b)
                covered = remaining
            if not (0 < used_a <= a and 0 < used_b <= b and 4 * used_a * used_b >= covered**2):
                raise SystemExit("Invalid midpoint budget")
            available[p] -= used_a
            available[q] -= used_b
            remaining -= covered
    return True


def certify_thirds(coefficients):
    # The two negative exponents lie one and two thirds along [(6,4),(9,1)].
    certificate = {(6, 4): 5, (9, 1): 4, (7, 3): -6, (8, 2): -3}
    return all(3 * coefficients.get(power, 0) >= certificate.get(power, 0)
               for power in coefficients.keys() | certificate.keys())


def main():
    marks = ((0, 1), (2, 6))
    background = tuple(edge for edge in EDGES if edge not in marks)
    raw = rayleigh_coefficients(marks, background)
    parts = certify_homogeneous_parts(raw, marks, background)
    checked = 0
    by_midpoints = 0
    by_thirds = 0
    for specialized in specialized_parts(parts[:-1], len(background)):
        checked += 1
        for degree, polynomial in specialized.items():
            if min(polynomial.values(), default=0) >= 0:
                continue
            for middle, largest in permutations(range(3), 2):
                shifted = shifted_coefficients(polynomial, middle, largest)
                if min(shifted.values()) >= 0:
                    continue
                if certify_by_midpoints(shifted):
                    by_midpoints += 1
                elif degree == 11 and certify_thirds(shifted):
                    by_thirds += 1
                else:
                    raise SystemExit(f"Could not certify degree {degree} in partition {checked}")
    if checked != 9330:
        raise SystemExit("Expected 9330 partitions of ten edges into three nonempty parts")
    print(f"Verified all six activity orders in {checked:,} three-part partitions")
    print(f"Used midpoint bounds in {by_midpoints:,} cases and thirds in {by_thirds}")


if __name__ == "__main__":
    main()
