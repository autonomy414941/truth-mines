"""Check the twist degree formulas on closed two-strand diagrams over Z[A,A^-1]."""

import argparse
from itertools import product
from math import prod


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for exponent, coefficient in polynomial.items():
            result[exponent] = result.get(exponent, 0) + coefficient
    return {exponent: coefficient for exponent, coefficient in result.items() if coefficient}


def scale(polynomial, coefficient):
    return {e: coefficient * c for e, c in polynomial.items() if coefficient * c}


def shift(polynomial, exponent):
    return {e + exponent: c for e, c in polynomial.items()}


def multiply(left, right):
    result = {}
    for i, a in left.items():
        for j, b in right.items():
            result[i + j] = result.get(i + j, 0) + a * b
    return {exponent: coefficient for exponent, coefficient in result.items() if coefficient}


ONE = {0: 1}
LOOP = {-2: -1, 2: -1}
X_SKEIN = {1: -1, 3: 1}


def compose(left, right):
    identity, turnback = left
    other_identity, other_turnback = right
    return (
        multiply(identity, other_identity),
        add(
            multiply(identity, other_turnback),
            multiply(turnback, other_identity),
            multiply(LOOP, multiply(turnback, other_turnback)),
        ),
    )


def crossing(sign):
    return {sign: 1}, {-sign: 1}


def twist(length, positives):
    # The quarter-turn to put the seed strands side by side reverses which
    # bracket smoothing is I. A second quarter-turn brings the stack back.
    block = ONE, {}
    signs = (-1,) * (length - positives) + (1,) * positives
    for sign in signs:
        block = compose(block, crossing(-sign))
    identity, turnback = block
    return turnback, identity


def closed_jones(tangles, writhe):
    bracket = ONE, {}
    for tangle in tangles:
        bracket = compose(bracket, tangle)
    identity, turnback = bracket
    closed = add(multiply(LOOP, identity), turnback)
    normalized = scale(shift(closed, -3 * writhe), (-1) ** (writhe % 2))
    if any(exponent % 2 for exponent in normalized):
        raise ValueError("odd exponent of A after normalization")
    return {-(exponent // 2): coefficient for exponent, coefficient in normalized.items()}


def family(lengths, positives, last_sign):
    tangles = [twist(length, count) for length, count in zip(lengths, positives)]
    writhe = sum(2 * count - length for length, count in zip(lengths, positives)) + last_sign
    return closed_jones([*tangles, crossing(last_sign)], writhe)


def delta(table, coordinates, low, high):
    terms = []
    for bits in product((0, 1), repeat=len(coordinates)):
        point = list(low)
        for bit, coordinate in zip(bits, coordinates):
            if bit:
                point[coordinate] = high[coordinate]
        terms.append(scale(table[tuple(point)], (-1) ** (len(bits) - sum(bits))))
    return add(*terms)


def jvp_degree(polynomial):
    return max(-min(polynomial), max(polynomial) - 1) if polynomial else float("-inf")


def check(condition, description):
    if not condition:
        raise ValueError(description)


def taylor_second(polynomial):
    return sum(coefficient * (e * (e - 1) // 2) for e, coefficient in polynomial.items())


def verify_grid(lengths, last_sign, expected_mixed):
    table = {
        indices: family(lengths, indices, last_sign)
        for indices in product(*(range(length + 1) for length in lengths))
    }
    middle = tuple(length // 2 for length in lengths)
    upper = tuple(index + 1 for index in middle)
    lower_corner = (0,) * len(lengths)
    ambient_degree = max(map(jvp_degree, table.values()))
    corner_degree = max(jvp_degree(table[point]) for point in product(
        *((0, length) for length in lengths)
    ))
    check(ambient_degree == corner_degree, "an interior state beats the corner degree")

    subsets = [
        tuple(i for i, bit in enumerate(bits) if bit)
        for bits in product((0, 1), repeat=len(lengths))
    ]
    degree_terms = []
    for coordinates in subsets:
        seed_jump = delta(table, coordinates, middle, upper)
        degree_terms.append(jvp_degree(seed_jump) + 4 * sum(middle[i] for i in coordinates))
        for coordinate in coordinates:
            seed_jump = multiply(seed_jump, {
                4 * (j - middle[coordinate]): 1 for j in range(lengths[coordinate])
            })
        # Outside the varied face the two computations must both use the middle values.
        low = tuple(0 if i in coordinates else middle[i] for i in range(len(lengths)))
        check(delta(table, coordinates, low, lengths) == seed_jump,
              f"endpoint amplification fails for {coordinates}")
    check(ambient_degree == max(degree_terms), "exact maximum degree formula fails")

    if len(lengths) == 2:
        whole = (0, 1)
        mixed = delta(table, whole, lower_corner, lengths)
        check(taylor_second(mixed) == expected_mixed * prod(lengths),
              "mixed endpoint Taylor coefficient is wrong")
        check(all(e % 2 == 0 for e in mixed), "mixed knot polynomial has a half-integer exponent")
        residue = [sum(c for e, c in mixed.items() if (e // 2) % 3 == i) for i in range(3)]
        check(residue[0] == residue[1] == residue[2],
              "mixed difference does not vanish at primitive third roots")
        check(ambient_degree >= 2 * sum(lengths), "double smoothing degree bound fails")
    return table, ambient_degree


def verify_trefoil(length, cap, expected_mixed):
    table, degree = verify_grid((length, 1), 1, expected_mixed)
    mirror, mirror_degree = verify_grid((length, 1), -1, expected_mixed)
    for (count, exterior), value in table.items():
        reflected = mirror[length - count, 1 - exterior]
        check(reflected == {-e: c for e, c in value.items()}, "mirror convention is wrong")
    middle = length // 2
    check(table[middle + 1, 1] == {2: 1, 6: 1, 8: -1}, "trefoil normalization is wrong")
    check(all(table[j, 0] == ONE for j in range(length + 1)), "flat exterior sign changed")
    smoothing = closed_jones([crossing(1), crossing(1)], 2)
    for j in range(length):
        check(table[j + 1, 1] == add(shift(table[j, 1], 4), multiply(X_SKEIN, smoothing)),
              f"oriented skein recurrence fails at state {j}")
    check(degree == 2 * length + 5, "trefoil maximum degree does not match Barnett's formula")
    check(mirror_degree == 2 * length + 6, "mirror maximum degree is wrong")
    if cap is not None:
        check(degree <= cap, f"claimed cap {cap} fails at degree {degree}")
    return degree, mirror_degree


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int, default=23)
    parser.add_argument("--cap", type=int, help="test a proposed degree cap on the trefoil")
    parser.add_argument("--mixed-coefficient", type=int, default=-12)
    args = parser.parse_args()
    if args.length < 1 or args.length % 2 == 0:
        parser.error("--length must be positive and odd")
    try:
        degree, mirror_degree = verify_trefoil(args.length, args.cap, args.mixed_coefficient)
        for lengths in ((1, 1), (3, 5), (7, 3), (3, 3, 3)):
            verify_grid(lengths, 1, args.mixed_coefficient)
        print(f"Length {args.length}: trefoil maximum {degree}; mirror maximum {mirror_degree}")
        print("Verified exact degree and mixed endpoint formulas on signed twist grids")
    except ValueError as error:
        parser.exit(1, f"Verification failed: {error}\n")


if __name__ == "__main__":
    main()
