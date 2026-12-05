"""Exact finite checks for the agreement lift and the two constructions."""

import argparse
from fractions import Fraction
from itertools import combinations, product
from math import comb


TRIPLES = ("134", "125", "145", "234", "235", "126", "136", "246", "356", "456")


def require(condition, description):
    if not condition:
        raise SystemExit(description)


def check_agreement(wrong_agreement):
    for q in range(2, 6):
        p = Fraction(1, q)
        states = []
        for bits in product(range(2), repeat=q):
            count = sum(bits)
            mass = p**count * (1 - p)**(q - count)
            label = [Fraction(bit, count) for bit in bits] if count else [p] * q
            if wrong_agreement:
                label = [p] * q
            states.append((bits, mass, label))

        agreement = derivative = Fraction(0)
        for (left, mass_x, labels_x), (right, mass_y, labels_y) in product(states, repeat=2):
            common_label = sum(x * y for x, y in zip(labels_x, labels_y))
            weighted = mass_x * mass_y * common_label
            agreement += weighted
            slope = sum(
                (1 / (p if y else 1 - p) if x == y else 0) - 1
                for x, y in zip(left, right)
            )
            derivative += weighted * slope
        require(agreement == p, f"independent agreement mismatch at q={q}")
        require(
            derivative == (1 - (1 - p)**(q - 1))**2 >= Fraction(1, 4),
            f"agreement derivative mismatch at q={q}",
        )


def check_boolean(wrong_triple):
    triples = TRIPLES[:-1] if wrong_triple else TRIPLES
    accepted = [0] * 7
    for bits in product(range(2), repeat=6):
        weight = sum(bits)
        value = weight - comb(weight, 2) + sum(
            all(bits[int(index) - 1] for index in triple) for triple in triples
        )
        require(value in (0, 1), f"non-Boolean value at {bits}")
        accepted[weight] += value

    # Expand the mean of the enumerated truth table in the monomial basis.
    coefficients = [
        sum(accepted[k] * (-1)**(degree - k) * comb(6 - k, degree - k)
            for k in range(degree + 1))
        for degree in range(7)
    ]
    require(coefficients == [0, 6, -15, 10, 0, 0, 0], "Boolean mean mismatch")
    for depth in range(1, 4):
        inputs = 6**depth
        p = Fraction(1, 16 * inputs)
        value, derivative = p, Fraction(1)
        for _ in range(depth):
            derivative *= sum(
                degree * coefficient * value**(degree - 1)
                for degree, coefficient in enumerate(coefficients[1:], start=1)
            )
            value = sum(coefficient * value**degree
                        for degree, coefficient in enumerate(coefficients))
        require(value <= inputs * p, f"Boolean mean bound failed at depth={depth}")
        require(derivative >= Fraction(15 * inputs, 16), f"Boolean slope failed at depth={depth}")


def check_trace_norm():
    # h(z) = 1 - 2 z_0 + 3 z_0 z_1 - z_0 z_1 z_2.
    coefficients = {(): 1, (0,): -2, (0, 1): 3, (0, 1, 2): -1}
    for q in range(2, 5):
        labels = tuple(product(range(q), repeat=3))
        first_row = {
            y: 1 - 2 * (y[0] == 0) + 3 * (y[:2] == (0, 0)) - (y == (0, 0, 0))
            for y in labels
        }
        trace = centered_trace = 0
        for size in range(4):
            for active in combinations(range(3), size):
                # Apply the first row to a tensor of 1's and copies of (1,-1,0,...).
                eigenvalue = sum(
                    first_row[y] * prod_sign(y, active) for y in labels
                ) * Fraction(1, q**3)
                expected = sum(Fraction(coeff, q**len(support))
                               for support, coeff in coefficients.items()
                               if set(active) <= set(support))
                require(eigenvalue == expected, f"agreement eigenvalue mismatch at q={q}, {active}")
                term = (q - 1)**size * abs(eigenvalue)
                trace += term
                if size:
                    centered_trace += term
        require(centered_trace <= trace <= 7, f"trace bound failed at q={q}")


def prod_sign(label, active):
    sign = 1
    for i in active:
        if label[i] > 1:
            return 0
        sign *= 1 - 2 * label[i]
    return sign


def chebyshev(degree, argument):
    previous, current = 1, argument
    for _ in range(1, degree):
        previous, current = current, 2 * argument * current - previous
    return current


def check_sparse_real():
    for degree in range(2, 5):
        b = q = 32 * degree**2
        p = Fraction(1, q)
        grid = [chebyshev(degree, 1 - Fraction(2 * j, b)) for j in range(b + 1)]
        # Sum the finite differences over the exact Bin(b-1,p) distribution.
        slope = b * sum(
            comb(b - 1, j) * Fraction((q - 1)**(b - 1 - j), q**(b - 1))
            * (grid[j + 1] - grid[j]) for j in range(b)
        )
        tau_slope = (1 - (1 - p)**(q - 1))**2
        require(abs(slope + 2 * degree**2) <= Fraction(3 * degree**2, 16),
                f"sparse Chebyshev derivative estimate failed at degree={degree}")
        require(abs(tau_slope * slope / 2) >= Fraction(degree**2, 5),
                f"sparse real separation failed at degree={degree}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    controls = parser.add_mutually_exclusive_group()
    controls.add_argument("--wrong-agreement", action="store_true")
    controls.add_argument("--wrong-triple", action="store_true")
    args = parser.parse_args()
    check_agreement(args.wrong_agreement)
    check_boolean(args.wrong_triple)
    check_trace_norm()
    check_sparse_real()
    print("Exact agreement, Boolean, trace, and sparse real checks passed.")


if __name__ == "__main__":
    main()
