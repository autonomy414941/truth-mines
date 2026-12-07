"""Exact arithmetic for the fixed-point, branch-monodromy and signature tests."""

from fractions import Fraction
from itertools import product


ROWS = (
    (3, "3", ((1, 2), (1, 2), (1, 2)), 0),
    (5, "5", ((1, 4), (4, 3), (1, 2)), 0),
    (7, "7,1", ((1, 3), (6, 2), (4, 5)), 0),
    (7, "7,2", ((1, 6), (6, 5), (1, 2)), 0),
    (7, "7,3", ((2, 3), (2, 6), (4, 6)), 6),
    (7, "7,4", ((1, 4), (6, 3), (3, 4)), 0),
    (7, "7,5", ((1, 3), (6, 2), (4, 5)), 0),
    (11, "11,1", ((2, 3), (2, 10), (3, 1)), 9),
    (11, "11,2", ((1, 3), (10, 2), (8, 9)), 0),
    (13, "13,1", ((1, 6), (1, 8), (6, 5)), 11),
    (13, "13,2", ((3, 4), (10, 1), (9, 12)), 0),
    (19, "19", ((1, 12), (18, 11), (7, 8)), 0),
)


def equal(actual, expected, description):
    if actual != expected:
        raise ValueError(f"{description}: got {actual!r}, expected {expected!r}")


def determinant_residue(p, pairs):
    value = sum(Fraction(a + b, a * b) for a, b in pairs)
    return value.numerator * pow(value.denominator, -1, p) % p


def common_weights(p, pairs, marking):
    return tuple(tuple(w * pow(x, -1, p) % p for w in pair)
                 for pair, x in zip(pairs, marking, strict=True))


def peripheral_exponents(p, branches, marking):
    return tuple(x * pow(t, -1, p) % p
                 for weights, x in zip(branches, marking, strict=True)
                 for t in weights)


def enumerate_markings(p, pairs, branches):
    solutions = []
    for second, third in product(range(1, p), repeat=2):
        marking = (1, second, third)
        exponents = peripheral_exponents(p, branches, marking)
        if sum(exponents) % p == 0:
            if determinant_residue(p, common_weights(p, pairs, marking)) == 0:
                solutions.append(marking)
    return solutions


def projective_weights(p, coordinates):
    return tuple(tuple((w - u) % p for w in coordinates if w != u)
                 for u in coordinates)


def unordered(pairs):
    return sorted(tuple(sorted(pair)) for pair in pairs)


def signature_identity(p, pairs):
    """Clear all denominators in Z[z]/(z^p-1), then test modulo Phi_p."""
    difference = [0] * p
    for chosen in range(-1, len(pairs)):
        polynomial = [1] + [0] * (p - 1)
        for index, pair in enumerate(pairs):
            sign = 1 if index == chosen else -1
            for w in pair:
                if w % p == 0:
                    raise ValueError("signature denominator vanishes")
                polynomial = [c + sign * polynomial[(j - w) % p]
                              for j, c in enumerate(polynomial)]
        for j, c in enumerate(polynomial):
            difference[j] += -c if chosen == -1 else c
    return len(set(difference)) == 1


def signature_terms(field, root, pairs):
    def factor(weight):
        power = pow(root, weight, field)
        return (1 + power) * pow(1 - power, -1, field) % field
    return tuple(factor(a) * factor(b) % field for a, b in pairs)


def run():
    for p, name, pairs, expected in ROWS:
        equal(signature_identity(p, pairs), True, f"printed signature at {name}")
        for k in range(1, p):
            changed = tuple(tuple(k * w % p for w in pair) for pair in pairs)
            equal(determinant_residue(p, changed), expected * pow(k, -1, p) % p,
                  f"common generator for {name} at power {k}")

    seven = ((2, 3), (2, 6), (4, 6))
    branches = ((1,), (2, 6), (2, 6))
    seven_mark = (1, 5, 4)
    equal(enumerate_markings(7, seven, branches), [seven_mark], "order seven")
    equal(peripheral_exponents(7, branches, seven_mark), (1, 6, 2, 2, 3),
          "peripheral exponents")
    equal(sum(peripheral_exponents(7, branches, (1, 1, 1))) % 7, 0,
          "the printed marking passes monodromy alone")
    actual = common_weights(7, seven, seven_mark)
    equal(actual, ((2, 3), (6, 4), (1, 5)), "order-seven weights")
    equal(unordered(actual), unordered(projective_weights(7, (0, 2, 3))),
          "order-seven projective realization of tangent data")
    branch_pairs = tuple(tuple(sorted(e * w % 7 for w in pair))
                         for exponents, pair in zip(((1,), (6, 2), (2, 3)),
                                                    actual, strict=True)
                         for e in exponents)
    equal(branch_pairs, ((2, 3), (1, 3), (1, 5), (2, 3), (1, 3)),
          "normalized branch pairs in the source order")

    smooth = ((1,), (1,), (1,))
    equal(enumerate_markings(11, ((2, 3), (1, 5), (1, 4)), smooth), [],
          "order eleven, including the normalization of the cusp")
    thirteen = ((1, 6), (1, 8), (1, 3))
    mark = (1, 7, 5)
    equal(enumerate_markings(13, thirteen, smooth), [mark], "order thirteen")
    pairs = common_weights(13, thirteen, mark)
    equal(pairs, ((1, 6), (2, 3), (8, 11)), "order-thirteen weights")
    equal(pow(10, 13, 53), 1, "nonidentity thirteenth root")
    residues = signature_terms(53, 10, pairs)
    equal(residues, (29, 10, 17), "finite-field specialization")
    equal(sum(residues) % 53, 3, "signature obstruction")
    equal(signature_identity(13, pairs), False, "exact cyclotomic obstruction")
    equal(signature_identity(7, actual), True, "surviving order-seven marking")
    for p in sorted({row[0] for row in ROWS}):
        for k in range(2, p):
            controls = projective_weights(p, (0, 1, k))
            equal(determinant_residue(p, controls), 0, "projective determinant")
            equal(signature_identity(p, controls), True, "projective signature")
    print("PASS: 12 printed rows, all unit rescalings, normalized markings "
          "at 7/11/13, cyclotomic and finite-field signatures, projective controls.")


if __name__ == "__main__":
    run()
