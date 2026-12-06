"""Point sets, row families and exact linear algebra shared by the checkers.

The notation follows arXiv:2612.02284v1: an integer m >= 2, a prime q,
integers v_i = i mod m, D = (m + 1) q, K = D + q, the set
V = {(x, y) : y >= 0, |y| <= K, 0 <= m q x + v.y < K} and S = V u (V + e').
"""
import math
from fractions import Fraction

PRIME = (1 << 61) - 1


def vectors_up_to(length, total):
    """All tuples of `length` non-negative integers with sum at most `total`."""
    if length == 0:
        yield ()
        return
    for first in range(total + 1):
        for rest in vectors_up_to(length - 1, total - first):
            yield (first,) + rest


def region(m, q, v, bound):
    """The set V for the bound K = `bound`, as a list of (x, y)."""
    step = m * q
    points = []
    for y in vectors_up_to(m, bound):
        shift = sum(a * b for a, b in zip(v, y))
        x = -(shift // step)
        while step * x + shift < bound:
            points.append((x, y))
            x += 1
    return points


def doubled_region(m, q, v, bound):
    """The set S = V u (V + e'), sorted."""
    points = region(m, q, v, bound)
    return sorted(set(points) | {(x + 1, y) for x, y in points})


def weighted_exponents(m, q, degree):
    """All (r, nu) with q r + |nu| < degree."""
    r = 0
    while q * r < degree:
        for nu in vectors_up_to(m, degree - q * r - 1):
            yield r, nu
        r += 1


def monomial_row(point, exponents, modulus=None):
    """The values x^r y^nu at one point, exact or reduced modulo `modulus`."""
    x, y = point
    row = []
    for r, nu in exponents:
        value = x ** r
        for base, power in zip(y, nu):
            value *= base ** power
        row.append(value if modulus is None else value % modulus)
    return row


def rank_mod_prime(rows, columns, prime=PRIME):
    """Rank over the field with `prime` elements; stops at full column rank."""
    pivots = {}
    for row in rows:
        row = [entry % prime for entry in row]
        for column in range(columns):
            entry = row[column]
            if not entry:
                continue
            pivot = pivots.get(column)
            if pivot is None:
                inverse = pow(entry, prime - 2, prime)
                pivots[column] = [(inverse * other) % prime for other in row]
                break
            row = [(a - entry * b) % prime for a, b in zip(row, pivot)]
        if len(pivots) == columns:
            break
    return len(pivots)


def rational_kernel_vector(rows, columns):
    """A non-zero rational vector c with rows . c = 0, or None if there is none."""
    reduced = []
    pivot_columns = []
    for row in rows:
        row = [Fraction(entry) for entry in row]
        for pivot_row, column in zip(reduced, pivot_columns):
            if row[column]:
                factor = row[column]
                row = [a - factor * b for a, b in zip(row, pivot_row)]
        column = next((index for index, entry in enumerate(row) if entry), None)
        if column is None:
            continue
        row = [entry / row[column] for entry in row]
        for index, other in enumerate(reduced):
            if other[column]:
                factor = other[column]
                reduced[index] = [a - factor * b for a, b in zip(other, row)]
        reduced.append(row)
        pivot_columns.append(column)
    free = next((c for c in range(columns) if c not in pivot_columns), None)
    if free is None:
        return None
    vector = [Fraction(0)] * columns
    vector[free] = Fraction(1)
    for row, column in zip(reduced, pivot_columns):
        vector[column] = -row[free]
    return vector


def independent_columns(rows, prime=PRIME):
    """Column indices of a square submatrix that is invertible modulo `prime`."""
    matrix = [[entry % prime for entry in row] for row in rows]
    size = len(matrix)
    chosen = []
    done = 0
    for column in range(len(matrix[0])):
        pivot = next((i for i in range(done, size) if matrix[i][column]), None)
        if pivot is None:
            continue
        matrix[done], matrix[pivot] = matrix[pivot], matrix[done]
        inverse = pow(matrix[done][column], prime - 2, prime)
        matrix[done] = [(inverse * entry) % prime for entry in matrix[done]]
        for i in range(done + 1, size):
            factor = matrix[i][column]
            if factor:
                matrix[i] = [(a - factor * b) % prime for a, b in zip(matrix[i], matrix[done])]
        chosen.append(column)
        done += 1
        if done == size:
            break
    return chosen


def exact_determinant(matrix):
    """Determinant of a square integer matrix by fraction-free elimination."""
    matrix = [row[:] for row in matrix]
    size = len(matrix)
    sign = 1
    previous = 1
    for k in range(size - 1):
        if matrix[k][k] == 0:
            swap = next((i for i in range(k + 1, size) if matrix[i][k]), None)
            if swap is None:
                return 0
            matrix[k], matrix[swap] = matrix[swap], matrix[k]
            sign = -sign
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                matrix[i][j] = (matrix[i][j] * matrix[k][k] - matrix[i][k] * matrix[k][j]) // previous
        previous = matrix[k][k]
    return sign * matrix[-1][-1]


def valuation(number, prime):
    """The exponent of `prime` in a non-zero integer."""
    count = 0
    while number % prime == 0:
        number //= prime
        count += 1
    return count


def prime_factors(number):
    """The distinct prime factors of an integer >= 2, in increasing order."""
    factors = []
    candidate = 2
    while candidate * candidate <= number:
        if number % candidate == 0:
            factors.append(candidate)
            while number % candidate == 0:
                number //= candidate
        candidate += 1
    if number > 1:
        factors.append(number)
    return factors


def primitive_coordinates(values):
    """Coprime integers proportional to a list of non-zero rational numbers."""
    denominator = 1
    for value in values:
        denominator = denominator * value.denominator // math.gcd(denominator, value.denominator)
    integers = [int(value * denominator) for value in values]
    common = 0
    for integer in integers:
        common = math.gcd(common, integer)
    return [integer // common for integer in integers]


def height_rows(m, q, v, z, w, rho_star, rho):
    """The rows A_{r,nu} and C_beta of Lemma 3.1 on S, with the data needed to judge them."""
    degree = (m + 1) * q
    bound = degree + q
    points = doubled_region(m, q, v, bound)
    shift = (bound + 1) // 2
    values = []
    for x, y in points:
        value = Fraction(z) ** x
        for base, power in zip(w, y):
            value *= Fraction(base) ** power
        values.append(value)
    coordinates = primitive_coordinates(values)
    polynomial_rows = [
        [math.comb(x + shift, r) * math.prod(math.comb(a, b) for a, b in zip(y, nu)) for x, y in points]
        for r, nu in weighted_exponents(m, q, degree)
    ]
    betas = [beta for beta in vectors_up_to(m, degree) if 2 * sum(beta) < degree]
    character_rows = []
    for beta in betas:
        row = []
        for (x, y), coordinate in zip(points, coordinates):
            if any(a < b for a, b in zip(y, beta)):
                row.append(0)
                continue
            entry = coordinate * math.prod(math.comb(a, b) for a, b in zip(y, beta))
            entry *= rho_star ** (bound - sum(y))
            for factor, a, b in zip(rho, y, beta):
                entry *= factor ** (a - b)
            row.append(entry)
        character_rows.append(row)
    return {
        "degree": degree,
        "bound": bound,
        "points": points,
        "coordinates": coordinates,
        "polynomial_rows": polynomial_rows,
        "character_rows": character_rows,
        "betas": betas,
    }
