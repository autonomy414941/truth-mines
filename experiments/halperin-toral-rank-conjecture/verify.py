"""Check the finite plane ranks, twist centralizer and Euler coefficient norm."""

import argparse
from itertools import combinations
from math import comb


PRIME = 101


def rank(rows):
    """Row rank over F_101; maximal rank also certifies rank over Q."""
    pivots = {}
    for row in rows:
        row = [entry % PRIME for entry in row]
        for column in range(len(row)):
            entry = row[column]
            if not entry:
                continue
            if column not in pivots:
                inverse = pow(entry, -1, PRIME)
                pivots[column] = [value * inverse % PRIME for value in row]
                break
            row = [
                (value - entry * pivot) % PRIME
                for value, pivot in zip(row, pivots[column])
            ]
    return len(pivots)


def wedge(plane):
    first, second = plane
    return [
        first[i] * second[j] - first[j] * second[i]
        for i, j in combinations(range(len(first)), 2)
    ]


def graph_matrix(j, i, m, omit_shear):
    a = (j + 1) ** i
    if j == 1 and i == m - 2:
        return ((a, 0), (0, 2 * a))
    if j == 1 and i == m - 1 and not omit_shear:
        return ((a, a), (0, a))
    return ((a, 0), (0, a))


def projected_planes(s, m, omit_shear):
    for i in range(m):
        yield (2 * i, 2 * i + 1), tuple(
            [int(k == 2 * i + j) for k in range(2 * m)] for j in range(2)
        )
    for j in range(s):
        blocks = [graph_matrix(j, i, m, omit_shear) for i in range(m)]
        yield (0, 1), tuple(
            [row[column] for block in blocks for row in block] for column in range(2)
        )


def quotient(plane, pivots, basis):
    p, q = pivots
    first, second = basis
    if (first[p], first[q], second[p], second[q]) != (1, 0, 0, 1):
        raise ValueError("Quotient basis must be the identity on its pivot coordinates.")
    return tuple(
        [entry - vector[p] * first[i] - vector[q] * second[i]
         for i, entry in enumerate(vector) if i != p and i != q]
        for vector in plane
    )


def commutator_rows(matrix):
    # One column of XT - TX per matrix unit of X.
    for i, j in ((0, 0), (0, 1), (1, 0), (1, 1)):
        yield [
            int(r == i) * matrix[j][c] - int(c == j) * matrix[r][i]
            for r, c in ((0, 0), (0, 1), (1, 0), (1, 1))
        ]


def euler_norm(dimensions):
    coefficients = [1]
    for weight, count in enumerate(dimensions, start=1):
        for _ in range(count):
            length = len(coefficients)
            coefficients.extend([0] * weight)
            for i in range(length - 1, -1, -1):
                coefficients[i + weight] -= coefficients[i]
    return sum(map(abs, coefficients))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omit-shear", action="store_true")
    parser.add_argument("--target-exponent", type=int)
    args = parser.parse_args()
    s, m = 5, 15
    planes = list(projected_planes(s, m, args.omit_shear))
    if rank(wedge(plane) for _, plane in planes) != m + s:
        raise SystemExit("Projected plane wedges are dependent.")
    for index, (pivots, basis) in enumerate(planes):
        if rank(wedge(quotient(plane, pivots, basis))
                for j, (_, plane) in enumerate(planes) if j != index) != m + s - 1:
            raise SystemExit(f"Projected plane wedges are dependent in quotient {index}.")

    # A rank calculation needs the same X for both commutators.
    left = commutator_rows(graph_matrix(1, m - 2, m, args.omit_shear))
    right = commutator_rows(graph_matrix(1, m - 1, m, args.omit_shear))
    centralizer_dimension = 4 - rank(a + b for a, b in zip(left, right))
    if centralizer_dimension != 1:
        raise SystemExit(f"Twist centralizer has dimension {centralizer_dimension}, expected 1.")

    k, n = 2 * s, 2 * (s + m)
    b = comb(k, 2) + m + s
    w, u = comb(n, 2), k * (k**2 - 1) // 3 + 2 * (m + s)
    z = w - b + u
    lower_exponent = z - 5
    upper_exponent = z - 4 if args.target_exponent is None else args.target_exponent
    norm_bits = euler_norm((n, w, u)).bit_length()
    if norm_bits > upper_exponent:
        raise SystemExit(f"Euler norm has {norm_bits} bits; strict upper exponent {upper_exponent} fails.")
    if args.target_exponent is None and norm_bits <= lower_exponent:
        raise SystemExit(f"Euler norm has {norm_bits} bits; lower exponent {lower_exponent} fails.")

    print(f"Verified {m+s} independent wedges and all {m+s} quotient ranks.")
    print(f"Twist centralizer dimension: {centralizer_dimension}.")
    print(f"Lie dimensions: {n}, {w}, {u}; center: {z}.")
    if args.target_exponent is None:
        print(f"2^{lower_exponent} <= Euler norm < 2^{upper_exponent}.")
    else:
        print(f"Euler norm < 2^{upper_exponent}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
