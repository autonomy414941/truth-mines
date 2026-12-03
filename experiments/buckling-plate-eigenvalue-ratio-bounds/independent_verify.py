#!/usr/bin/env python3
"""Verify the cell certificates for the two planar eigenvalue ratio bounds."""

import argparse
import gzip
import json
import math
import re
import sys
import zlib
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path


class InvalidCertificate(ValueError):
    pass


RATIONAL = re.compile(r"[-+]?[0-9]+(?:/[-+]?[0-9]+)?")
CLAIMS = {
    "buckling": (15, Fraction(991, 500)),
    "plate": (100, Fraction(2501, 500)),
}
JET = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))
X, Y = {(1, 0): 1}, {(0, 1): 1}
DIFFERENCE = {(2, 0): 1, (0, 2): -1}
RADIUS_SQUARED = {(2, 0): 1, (0, 2): 1}
U = {(0, 0, 0, 0): 1}
CONSTANT = None


def rational(value):
    if not isinstance(value, str) or RATIONAL.fullmatch(value) is None:
        raise InvalidCertificate("expected an integer or fraction string")
    numerator, slash, denominator = value.partition("/")
    return Fraction(int(numerator), int(denominator) if slash else 1)


def reject_number(value):
    raise InvalidCertificate(f"JSON number {value!r} must be a string")


def object_from_pairs(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise InvalidCertificate(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def read_document(path):
    if path.suffixes[-2:] == [".json", ".gz"]:
        opener = gzip.open
    elif path.suffix == ".json":
        opener = open
    else:
        raise InvalidCertificate("expected a .json or .json.gz file")
    with opener(path, "rt", encoding="utf-8") as source:
        return json.load(
            source, object_pairs_hook=object_from_pairs,
            parse_int=reject_number, parse_float=reject_number,
            parse_constant=reject_number,
        )


def require_keys(obj, expected, description):
    if not isinstance(obj, dict) or obj.keys() != set(expected):
        raise InvalidCertificate(f"wrong fields in {description}")


def monomials(max_degree):
    for degree in range(max_degree + 1):
        for j in range(degree + 1):
            yield degree - j, j


def jet(polynomial, derivative=(0, 0)):
    return {powers + derivative: value for powers, value in polynomial.items()}


def partial(expression, axis):
    terms = defaultdict(int)
    for term, coefficient in expression.items():
        if not coefficient:
            continue
        power = list(term)
        if power[axis]:
            power[axis] -= 1
            terms[tuple(power)] += coefficient * term[axis]
        derivative = list(term)
        derivative[2 + axis] += 1
        terms[tuple(derivative)] += coefficient
    return terms


def accumulate(target, source, multiplier=1):
    if multiplier:
        for key, value in source.items():
            target[key] += multiplier * value


def laplacian(expression):
    result = partial(partial(expression, 0), 0)
    accumulate(result, partial(partial(expression, 1), 1))
    return result


def product(left, right):
    """Return the formal integral of a product of two weighted jets."""
    row = defaultdict(int)
    for (i, j, *alpha), v in left.items():
        for (p, q, *beta), w in right.items():
            earlier, later = sorted((tuple(alpha), tuple(beta)))
            row[(i + p, j + q, earlier, later)] += v * w
    return row


def b_form(left, right, kind):
    if kind == "plate":
        return product(left, right)
    row = product(partial(left, 0), partial(right, 0))
    accumulate(row, product(partial(left, 1), partial(right, 1)))
    return row


def identity_rows(max_degree):
    for powers in monomials(max_degree):
        polynomial = {powers: 1}
        for alpha, beta in combinations_with_replacement(JET[:3], 2):
            weighted = jet(polynomial, alpha)
            other = jet({(0, 0): 1}, beta)
            for axis in (0, 1):
                row = product(partial(weighted, axis), other)
                accumulate(row, product(weighted, partial(other, axis)))
                yield row
        for gamma in JET[:3]:
            weighted = jet(polynomial, gamma)
            for first, second, pure in ((0, 1, (0, 2)), (1, 0, (2, 0))):
                # The third derivatives cancel before taking the formal integral.
                row = product(partial(weighted, first), jet({(0, 0): 1}, pure))
                accumulate(row, product(partial(weighted, second), jet({(0, 0): 1}, (1, 1))), -1)
                yield row


def lower_triangle(vectors, form):
    return [[form(v, w) for w in vectors[:i + 1]] for i, v in enumerate(vectors)]


def cell_system(kind, lam1, t, lo, hi):
    bounded = lo is not None and hi is not None
    degree = 2 if bounded else 1
    basis = [
        jet({powers: 1}, derivative)
        for powers in monomials(degree)
        for derivative in JET
        if (kind, sum(powers), derivative) != ("buckling", degree, (0, 0))
    ]
    equations = list(identity_rows(2 * degree))
    lap_u = laplacian(U)
    for powers in monomials(2 * degree):
        test = jet({powers: 1})
        row = product(lap_u, laplacian(test))
        accumulate(row, b_form(U, test, kind), -lam1)
        equations.append(row)

    gauges = [jet(X), jet(Y)]
    if bounded:
        gauges.append(jet(DIFFERENCE))
    equations.extend(b_form(gauge, U, kind) for gauge in gauges)
    norm = b_form(U, U, kind)
    norm[CONSTANT] = -1
    equations.append(norm)

    def ritz(left, right):
        row = defaultdict(int)
        accumulate(row, product(laplacian(left), laplacian(right)), Fraction(1, lam1))
        accumulate(row, b_form(left, right, kind), -t)
        return row

    trials = list(gauges)
    if bounded:
        midpoint = (hi + lo) / 2
        half_width = (hi - lo) / 2
        trials.append(jet({**RADIUS_SQUARED, (0, 0): -midpoint}))
    ritz_matrix = lower_triangle(trials, ritz)
    if bounded:
        ritz_matrix[-1][-1][CONSTANT] = (t - 1) * half_width**2

    overlap = b_form(jet(RADIUS_SQUARED), U, kind)
    inequalities = {}
    if lo is not None:
        inequalities["lower"] = overlap.copy()
        inequalities["lower"][CONSTANT] = -lo
    if hi is not None:
        upper = defaultdict(int)
        accumulate(upper, overlap, -1)
        upper[CONSTANT] = hi
        inequalities["upper"] = upper
    return (lower_triangle(basis, product), ritz_matrix), equations, inequalities


def positive_triangle(raw, size):
    if not isinstance(raw, list) or len(raw) != size:
        raise InvalidCertificate("wrong multiplier matrix size")
    triangle = []
    for i, row in enumerate(raw):
        if not isinstance(row, list) or len(row) != i + 1:
            raise InvalidCertificate("multiplier matrix must use lower-triangular rows")
        triangle.append([rational(value) for value in row])

    scale = math.lcm(*(value.denominator for row in triangle for value in row))
    integer_triangle = [
        [value.numerator * (scale // value.denominator) for value in row]
        for row in triangle
    ]
    # Bareiss elimination: the successive pivots are leading principal minors.
    previous_pivot = 1
    for k in range(size):
        pivot = integer_triangle[k][k]
        if pivot <= 0:
            raise InvalidCertificate(f"matrix is not positive definite at pivot {k + 1}")
        for i in range(k + 1, size):
            for j in range(k + 1, i + 1):
                numerator = (
                    pivot * integer_triangle[i][j]
                    - integer_triangle[i][k] * integer_triangle[j][k]
                )
                integer_triangle[i][j], remainder = divmod(numerator, previous_pivot)
                if remainder:
                    raise InvalidCertificate("non-exact Bareiss division")
        previous_pivot = pivot
    return triangle


def cell_ends(cell):
    require_keys(cell, ("lo", "hi", "Z", "nu", "mu"), "cell")
    lo, hi = (None if cell[key] is None else rational(cell[key]) for key in ("lo", "hi"))
    if lo is None and hi is None:
        raise InvalidCertificate("cell must have a finite endpoint")
    if lo is not None and hi is not None and lo >= hi:
        raise InvalidCertificate("cell endpoints must be strictly increasing")
    return lo, hi


def check_cover(intervals):
    ordered = sorted(intervals, key=lambda interval: (interval[0] is not None, interval[0]))
    if not ordered or ordered[0][0] is not None:
        raise InvalidCertificate("cover is missing its left end cell")
    right = ordered[0][1]
    for lo, hi in ordered[1:]:
        if lo is not None and lo > right:
            raise InvalidCertificate(f"cover has a gap between {right} and {lo}")
        if hi is None:
            return
        right = max(right, hi)
    raise InvalidCertificate("cover is missing its right end cell")


def check_cell(cell, system):
    matrices, equations, inequalities = system
    if not isinstance(cell["Z"], list) or len(cell["Z"]) != len(matrices):
        raise InvalidCertificate("expected two matrix multipliers")
    if not isinstance(cell["mu"], list) or len(cell["mu"]) != len(equations):
        raise InvalidCertificate("wrong number of equality multipliers")
    require_keys(cell["nu"], inequalities, "inequality multipliers")

    total = defaultdict(Fraction)
    for raw, matrix in zip(cell["Z"], matrices):
        triangle = positive_triangle(raw, len(matrix))
        for i, (weight_row, form_row) in enumerate(zip(triangle, matrix)):
            for j, (weight, form) in enumerate(zip(weight_row, form_row)):
                accumulate(total, form, weight if i == j else 2 * weight)
    for name, form in inequalities.items():
        weight = rational(cell["nu"][name])
        if weight < 0:
            raise InvalidCertificate(f"negative {name} multiplier")
        accumulate(total, form, weight)
    for value, form in zip(cell["mu"], equations):
        accumulate(total, form, rational(value))

    constant = total.pop(CONSTANT, 0)
    if any(total.values()):
        raise InvalidCertificate("certificate has a nonzero moment coefficient")
    if constant >= 0:
        raise InvalidCertificate("certificate constant is not strictly negative")


def verify(document):
    require_keys(document, CLAIMS, "document")
    results = []
    for kind, (expected_lam1, claim) in CLAIMS.items():
        data = document[kind]
        require_keys(data, ("lam1", "t", "cells"), kind)
        lam1, t = rational(data["lam1"]), rational(data["t"])
        if lam1 != expected_lam1:
            raise InvalidCertificate(f"{kind}: expected lam1 = {expected_lam1}")
        if not 1 < t <= claim:
            raise InvalidCertificate(f"{kind}: t must be in (1, {claim}]")
        cells = data["cells"]
        if not isinstance(cells, list) or not cells:
            raise InvalidCertificate(f"{kind}: expected a nonempty list of cells")
        try:
            intervals = [cell_ends(cell) for cell in cells]
            check_cover(intervals)
        except InvalidCertificate as error:
            raise InvalidCertificate(f"{kind}: {error}") from error
        for i, (cell, (lo, hi)) in enumerate(zip(cells, intervals), start=1):
            try:
                check_cell(cell, cell_system(kind, expected_lam1, t, lo, hi))
            except InvalidCertificate as error:
                raise InvalidCertificate(f"{kind}, cell {i}: {error}") from error
        results.append((kind, len(cells), t))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        results = verify(read_document(args.certificate))
    except (ValueError, ZeroDivisionError, OSError, EOFError, RecursionError, zlib.error) as error:
        print(f"Rejected: {error}", file=sys.stderr)
        return 1
    for kind, count, bound in results:
        print(f"{kind}: {count} cells checked")
        print(f"{kind}: lambda_2/lambda_1 <= {bound} on every nonempty bounded open set of the plane")
    return 0


if __name__ == "__main__":
    sys.exit(main())
