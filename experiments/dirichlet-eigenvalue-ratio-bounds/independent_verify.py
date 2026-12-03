#!/usr/bin/env python3
"""Check the planar Dirichlet ratio certificates using only the standard library."""

import argparse
import gzip
import json
import math
import re
from fractions import Fraction
from itertools import product
from pathlib import Path


START = Fraction(1512, 1000)
END = Fraction(2539, 1000)
CLAIMS = (Fraction(3775663, 1024000), Fraction(5400747, 1024000))
RATIONAL = re.compile(r"[+-]?[0-9]+(?:/[0-9]+)?")
AXES = "xy"
PAIRS = ((0, 0), (0, 1), (1, 1))
MOMENTS = (
    "m", "c", "h_x", "h_y", "r_0_x", "r_0_y", "r_1_x", "r_1_y",
    *(f"{stem}_{i}{j}_{suffix}"
      for i, j in PAIRS
      for stem, suffixes in (("x1", ("x", "y")), ("x2", ("xx", "xy", "yy")), ("g", ("xx", "xy")))
      for suffix in suffixes),
)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def rational(value):
    if type(value) is int or (type(value) is str and RATIONAL.fullmatch(value)):
        return Fraction(value)
    raise ValueError(f"expected a rational integer or fraction string, got {value!r}")


def json_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def reject_number(value):
    raise ValueError(f"unexpected JSON number {value!r}")


def array(value, count, label):
    require(isinstance(value, list) and len(value) == count, f"wrong shape for {label}")
    return value


class Linear:
    """An affine form as sparse rational coefficients, with None for the constant."""

    def __init__(self, terms=None):
        self.terms = {key: value for key, value in (terms or {}).items() if value}

    def __add__(self, other):
        if not isinstance(other, Linear):
            other = Linear({None: other})
        terms = self.terms.copy()
        for key, value in other.terms.items():
            terms[key] = terms.get(key, 0) + value
        return Linear(terms)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1 * other)

    def __mul__(self, scalar):
        return Linear({key: value * scalar for key, value in self.terms.items()})

    __rmul__ = __mul__


ZERO = Linear()
ONE = Linear({None: 1})


def unknown(name):
    return Linear({name: 1})


def moment(stem, i, j, suffix):
    return unknown(f"{stem}_{min(i, j)}{max(i, j)}_{suffix}")


def mass(i, j):
    return ONE if i == j else unknown("m")


def first(i, j, axis):
    return moment("x1", i, j, axis)


def second(i, j, axis, other):
    return moment("x2", i, j, "".join(sorted(axis + other)))


def overlap(i, axis):
    return unknown(f"r_{i}_{axis}")


def trace_factor(exponents, i, j):
    a, b = exponents[i], exponents[j]
    return a * b / (a + b - 1)


def derivative(exponents, i, j, axis, other):
    xx = moment("g", i, j, "xx")
    if axis != other:
        return moment("g", i, j, "xy")
    if axis == "x":
        return xx
    return trace_factor(exponents, i, j) * mass(i, j) - xx


def chord(low, high, form):
    return (low + high) * form - low * high


def system(beta, alpha, gamma, x, t, cell):
    """Build the three moment blocks in the serialization order."""
    exponents = (Fraction(1), beta)
    indexed = list(product(range(2), AXES))
    gram = [[ZERO for _ in range(11)] for _ in range(11)]

    def put(row, column, value):
        gram[row][column] = gram[column][row] = value

    for i, j in PAIRS:
        put(i, j, mass(i, j))
    put(1, 10, unknown("c"))
    put(10, 10, ONE)
    for k, (i, axis) in enumerate(indexed):
        for j in range(2):
            put(j, 2 + k, first(j, i, axis))
        put(2 + k, 10, overlap(i, axis))
        put(6 + k, 10, (1 - x) / 2 * overlap(i, axis) if i == 0 else -1 * unknown("h_" + axis))
        for l, (j, other) in enumerate(indexed):
            if k <= l:
                put(2 + k, 2 + l, second(i, j, axis, other))
                put(6 + k, 6 + l, derivative(exponents, i, j, axis, other))
            if axis == other:
                put(2 + k, 6 + l, -exponents[j] / (exponents[i] + exponents[j]) * mass(i, j))

    mixed = [[unknown("m")] + [first(0, 1, axis) for axis in AXES]]
    mixed.extend([first(0, 1, axis)] + [second(0, 1, axis, other) for other in AXES] for axis in AXES)
    gradients = [[derivative(exponents, 0, 1, axis, other) for other in AXES] for axis in AXES]

    def projection(weights, axis, inner):
        return sum(weights[i] * inner(i, axis) for i in range(2))

    def shifted_energy(weights, axis, shift):
        result = ZERO
        for i, j in PAIRS:
            weight = weights[i] * weights[j] * (1 if i == j else 2)
            factor = trace_factor(exponents, i, j)
            constant = 2 * factor / (exponents[i] + exponents[j])
            result += weight * ((factor - shift) * second(i, j, axis, axis) + constant * mass(i, j))
        return result

    def with_u(i, axis):
        return first(0, i, axis)

    p = projection(gamma, "x", overlap)
    m, c = unknown("m"), unknown("c")
    p_lo, p_hi, m_lo, m_hi, c_lo, c_hi = cell
    equations = [projection(alpha, "y", with_u), projection(alpha, "y", overlap),
                 projection(gamma, "x", with_u)]
    inequalities = {
        "Y": shifted_energy(alpha, "y", t),
        "X": shifted_energy(gamma, "x", x if p_hi is None else t),
        "W": ((t - 1) * chord(m_lo, m_hi, m) + (t - x) * chord(c_lo, c_hi, c)
              + (trace_factor(exponents, 1, 1) - t)),
        "p_lo": p - p_lo,
        "m_lo": m - m_lo,
        "m_hi": m_hi * ONE - m,
        "c_lo": c - c_lo,
        "c_hi": c_hi * ONE - c,
    }
    if p_hi is not None:
        inequalities["X"] += (t - x) * chord(p_lo, p_hi, p)
        inequalities["p_hi"] = p_hi * ONE - p
    return [gram, mixed, gradients], equations, inequalities


def read_matrix(encoded, size):
    entries = iter(rational(item) for item in array(encoded, size * (size + 1) // 2, "matrix"))
    rows = [[0] * size for _ in range(size)]
    for i in range(size):
        for j in range(i, size):
            rows[i][j] = rows[j][i] = next(entries)
    return rows


def positive_definite(matrix):
    """Check symmetry and apply Sylvester's criterion by Bareiss elimination."""
    size = len(matrix)
    if not size or any(len(row) != size for row in matrix):
        return False
    if any(matrix[i][j] != matrix[j][i] for i in range(size) for j in range(i)):
        return False
    scale = math.lcm(*(value.denominator for row in matrix for value in row))
    work = [[int(value * scale) for value in row] for row in matrix]
    previous = 1
    for k in range(size):
        pivot = work[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, size):
            for j in range(i, size):
                numerator = pivot * work[i][j] - work[i][k] * work[k][j]
                quotient, remainder = divmod(numerator, previous)
                require(remainder == 0, "inexact fraction-free elimination")
                work[i][j] = work[j][i] = quotient
        previous = pivot
    return True


def check_endpoint(constraints, encoded):
    blocks, equations, inequalities = constraints
    matrices = [
        read_matrix(raw, len(block))
        for raw, block in zip(array(encoded["Z"], len(blocks), "Z"), blocks)
    ]
    require(all(positive_definite(z) for z in matrices), "matrix is not positive definite")
    mu = [rational(item) for item in array(encoded["mu"], len(equations), "mu")]
    require(isinstance(encoded["nu"], dict) and encoded["nu"].keys() == inequalities.keys(),
            "incorrect inequality multiplier keys")
    nu = {key: rational(value) for key, value in encoded["nu"].items()}
    require(all(weight >= 0 for weight in nu.values()), "negative inequality multiplier")

    total = {}
    def accumulate(weight, form):
        for key, value in form.terms.items():
            total[key] = total.get(key, 0) + weight * value

    for block, z in zip(blocks, matrices):
        for i in range(len(block)):
            for j in range(i, len(block)):
                accumulate(z[i][j] * (1 if i == j else 2), block[i][j])
    for weight, form in zip(mu, equations):
        accumulate(weight, form)
    for key, form in inequalities.items():
        accumulate(nu[key], form)
    require(set(total) <= {None, *MOMENTS}, "unexpected variable in certificate identity")
    for key in MOMENTS:
        coefficient = total.get(key, 0)
        require(coefficient == 0, f"nonzero coefficient of {key}: {coefficient}")
    require(total.get(None, 0) < 0, "certificate constant is not strictly negative")
    return matrices, mu, nu


def check_sharing(left, left_cert, right, right_cert):
    """Check each varying form, including its affine constant coefficient."""
    left_blocks, left_eq, left_ineq = left
    right_blocks, right_eq, right_ineq = right
    left_z, left_mu, left_nu = left_cert
    right_z, right_mu, right_nu = right_cert

    def shared(left_form, right_form, lo, hi, label):
        require(left_form.terms == right_form.terms or lo == hi, f"unshared multiplier for {label}")

    for k, (a, b) in enumerate(zip(left_blocks, right_blocks)):
        for i in range(len(a)):
            for j in range(i, len(a)):
                shared(a[i][j], b[i][j], left_z[k][i][j], right_z[k][i][j], f"Z[{k}][{i}][{j}]")
    for i, (a, b) in enumerate(zip(left_eq, right_eq)):
        shared(a, b, left_mu[i], right_mu[i], f"mu[{i}]")
    for key in left_ineq:
        shared(left_ineq[key], right_ineq[key], left_nu[key], right_nu[key], key)


def check_cover(cells):
    """Every open elementary box has constant membership in each cell."""
    p_cuts = sorted({Fraction(0)} | {v for cell in cells for v in cell[:2] if v is not None and v > 0})
    unit_cuts = [
        sorted({Fraction(0), Fraction(1)} | {v for cell in cells for v in cell[i:i+2] if 0 < v < 1})
        for i in (2, 4)
    ]

    def midpoints(cuts):
        return [(a + b) / 2 for a, b in zip(cuts, cuts[1:])]

    for p, m, c in product(midpoints(p_cuts) + [p_cuts[-1] + 1], *map(midpoints, unit_cuts)):
        require(any(pl <= p and (ph is None or p <= ph) and ml <= m <= mh and cl <= c <= ch
                    for pl, ph, ml, mh, cl, ch in cells), f"uncovered point {(p, m, c)}")
    # Closed cells also contain the boundaries of those elementary boxes.


def read_cell(raw):
    p_lo, p_hi, m_lo, m_hi, c_lo, c_hi = (
        None if i == 1 and item is None else rational(item)
        for i, item in enumerate(array(raw, 6, "cell"))
    )
    require(p_hi is None or p_lo <= p_hi, "reversed p interval")
    require(m_lo <= m_hi and c_lo <= c_hi, "reversed m or c interval")
    return p_lo, p_hi, m_lo, m_hi, c_lo, c_hi


def check_interval(entry, expected_lo):
    x = tuple(map(rational, array(entry["x"], 2, "x")))
    t = tuple(map(rational, array(entry["t"], 2, "t")))
    require(x[0] == expected_lo and x[0] < x[1], "gap, overlap, or empty x interval")
    require(all(b > a >= 1 for a, b in zip(x, t)), "expected t > x >= 1")
    beta = rational(entry["beta"])
    require(beta > 1, "exponent must exceed one")
    weights = [tuple(map(rational, array(entry[key], 2, key))) for key in ("al", "bb")]
    require(all(a > 0 and b >= 0 for a, b in weights), "invalid frame weights")

    cells = []
    for index, data in enumerate(entry["cells"], 1):
        try:
            cell = read_cell(data["cell"])
            left, right = [system(beta, *weights, a, b, cell) for a, b in zip(x, t)]
            lo = check_endpoint(left, data["lo"])
            hi = check_endpoint(right, data["hi"])
            check_sharing(left, lo, right, hi)
        except (KeyError, ValueError, TypeError, ZeroDivisionError) as error:
            raise ValueError(f"cell {index}: {error}") from error
        cells.append(cell)
    check_cover(cells)
    return x, t, len(cells), sum(cell[1] is None for cell in cells)


def bessel_partial(order, point, last):
    """Partial sum for J_order(point)/(point/2)**order."""
    y = (point / 2) ** 2
    require(y < (last + 2) * (last + order + 2), "Bessel remainder not alternating")
    return sum((-y) ** k / (math.factorial(k) * math.factorial(k + order)) for k in range(last + 1))


def ashbaugh_benguria_constant():
    lower0 = Fraction(24048, 10000)
    upper1 = Fraction(38318, 10000)
    require((lower0 / 2) ** 2 < 2, "J1 first two terms do not imply positivity")
    # J1 > 0 up to lower0, so J0 is decreasing there. J1 is positive near zero.
    require(bessel_partial(0, lower0, 11) > 0, "J0 lower bound")
    require(bessel_partial(1, upper1, 12) < 0, "J1 upper bound")
    ratio = (upper1 / lower0) ** 2
    require(ratio < END, "Ashbaugh–Benguria bound exceeds the covered range")
    return ratio


def yang_upper(x):
    require(1 <= x <= 2, "Yang monotonicity is used only on [1, 2]")
    radicand = 2 * x - (1 + x * x) / 2
    scale = 10**9
    upper_root = Fraction(math.isqrt(math.floor(radicand * scale**2)) + 1, scale)
    require(upper_root**2 > radicand, "Yang square root is not bounded above")
    return 1 + x + upper_root


def verify(path):
    path = Path(path)
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as stream:
        archive = json.load(stream, object_pairs_hook=json_object, parse_float=reject_number,
                            parse_constant=reject_number)
    ab = ashbaugh_benguria_constant()
    yang = yang_upper(START)
    third, total = yang, START + yang
    expected_lo, pairs, tails = START, 0, 0
    intervals = archive["intervals"]
    require(isinstance(intervals, list) and intervals, "missing intervals")
    for index, entry in enumerate(intervals, 1):
        try:
            x, t, cells, tail_cells = check_interval(entry, expected_lo)
        except (KeyError, ValueError, TypeError, ZeroDivisionError) as error:
            raise ValueError(f"interval {index}: {error}") from error
        expected_lo = x[1]
        pairs += cells
        tails += tail_cells
        third = max(third, *t)
        total = max(total, *(a + b for a, b in zip(x, t)))
        print(f"[{x[0]}, {x[1]}]: t = ({t[0]}, {t[1]}), {cells} pairs, {tail_cells} tail cells")
    require(expected_lo == END, "wrong final endpoint")
    require((third, total) == CLAIMS, "computed bounds differ from the stated claims")
    print(f"{len(intervals)} adjacent intervals, {pairs} pairs, {2 * pairs} endpoint certificates, "
          f"{6 * pairs} positive definite matrices, {tails} tail cells")
    print(f"Ashbaugh–Benguria ratio < {ab} < {END}")
    print(f"Yang at {START}: third < {yang}, sum < {START + yang}")
    print(f"lambda3/lambda1 <= {third}")
    print(f"(lambda2 + lambda3)/lambda1 <= {total}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default_path = Path(__file__).with_name("certificates.json.gz")
    if not default_path.is_file() and Path(__file__).with_name("certificates.json").is_file():
        default_path = Path(__file__).with_name("certificates.json")
    parser.add_argument("path", nargs="?", type=Path, default=default_path)
    args = parser.parse_args()
    try:
        verify(args.path)
    except (KeyError, OSError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.exit(1, f"Verification failed: {error}\n")


if __name__ == "__main__":
    main()
