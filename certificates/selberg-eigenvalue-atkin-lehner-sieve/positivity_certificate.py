"""Certificates that a sign and parity class has no exceptional newform.

Let T[m] enclose S[B_m] for a positive functional S[g] = sum_f h(r_f), h the
Fourier transform of g, the sum being over the spectral parameters r_f of the
class (real, or i t with 0 < t < 1/2 for an exceptional eigenvalue 1/4 - t^2).
For rational x_0 .. x_(M-1) put

    f(u) = sum_j x_j (hat(u - j delta) + hat(u + j delta)) / 2,   g = f * f,

with hat the piecewise linear function of height 1 supported on [-delta, delta].
Then h = F^2 with F(r) = int f(u) e^{iru} du real on the real and on the imaginary
axis, S[g] = sum_m c_m T[m] with explicit rational c_m, and

    (number of exceptional newforms) * min_{0 <= t <= 1/2} F(it)^2 <= S[g].
"""
from fractions import Fraction
from math import factorial

import ball


def gram_matrix(vector, size):
    """Float matrix A[j][k] = (T[j+k] + T[|j-k|]) / 2 from the midpoints of the enclosures."""
    mid = [ball.mid_float(v) for v in vector[:2 * size - 1]]
    return [[(mid[j + k] + mid[abs(j - k)]) / 2 for k in range(size)] for j in range(size)]


def solve_linear(matrix, rhs):
    """Gaussian elimination with partial pivoting in floats (a heuristic step, not part of the proof)."""
    n = len(rhs)
    a = [row[:] + [rhs[i]] for i, row in enumerate(matrix)]
    for col in range(n):
        pivot = max(range(col, n), key=lambda r: abs(a[r][col]))
        if a[pivot][col] == 0.0:
            raise ZeroDivisionError("singular matrix")
        a[col], a[pivot] = a[pivot], a[col]
        top = a[col]
        for r in range(col + 1, n):
            factor = a[r][col] / top[col]
            if factor:
                row = a[r]
                for c in range(col, n + 1):
                    row[c] -= factor * top[c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        acc = a[r][n]
        for c in range(r + 1, n):
            acc -= a[r][c] * x[c]
        x[r] = acc / a[r][r]
    return x


def candidate_coefficients(vector, size, delta, regularisation=1e-13):
    """Rational x minimising the float quadratic form subject to F(0) = 1 (heuristic)."""
    matrix = gram_matrix(vector, size)
    shift = regularisation * sum(matrix[j][j] for j in range(size)) / size
    for j in range(size):
        matrix[j][j] += shift
    y = solve_linear(matrix, [1.0] * size)
    scale = float(delta) * sum(y)
    return [Fraction(v / scale) for v in y]


def quadratic_form(vector, x):
    """Enclosure of S[f * f] = sum_{j,k} x_j x_k (T[j+k] + T[|j-k|]) / 2."""
    size = len(x)
    if len(vector) < 2 * size - 1:
        raise ValueError("the trace vector is too short for %d coefficients" % size)
    coeffs = [Fraction(0)] * (2 * size - 1)
    for j in range(size):
        for k in range(size):
            half = x[j] * x[k] / 2
            coeffs[j + k] += half
            coeffs[abs(j - k)] += half
    total = (0, 0)
    for c, t in zip(coeffs, vector):
        if c:
            total = ball.add(total, ball.mul_fraction(t, c.numerator, c.denominator))
    return total


def transform_coefficients(x, delta, terms):
    """Exact c_0 .. c_(terms-1) with F(it) = sum_n c_n t^(2n).

    c_n = delta^(2n+1) / (2n+2)! * sum_j x_j ((j+1)^(2n+2) - 2 j^(2n+2) + (j-1)^(2n+2)).
    """
    out = []
    for n in range(terms):
        e = 2 * n + 2
        acc = Fraction(0)
        for j, xj in enumerate(x):
            if xj:
                acc += xj * ((j + 1) ** e - 2 * j ** e + (j - 1) ** e)
        out.append(acc * delta ** (2 * n + 1) / factorial(e))
    return out


def _nonnegative_on(coeffs, lipschitz, lo, hi, depth):
    """True when sum coeffs[n] s^n >= 0 is certified for lo <= s <= hi."""
    mid = (lo + hi) / 2
    acc = ball.from_exact(coeffs[-1])
    point = ball.from_exact(mid)
    for c in reversed(coeffs[:-1]):
        acc = ball.add(ball.mul(acc, point), ball.from_exact(c))
    if ball.lower_fraction(acc) - lipschitz * (hi - lo) / 2 >= 0:
        return True
    if depth == 0:
        return False
    return (_nonnegative_on(coeffs, lipschitz, lo, mid, depth - 1)
            and _nonnegative_on(coeffs, lipschitz, mid, hi, depth - 1))


def transform_lower_bound(x, delta, grid=1024):
    """A rational m with F(it) >= m for all 0 <= t <= 1/2."""
    size = len(x)
    z = size * delta / 2
    weight = delta * sum(abs(v) for v in x)
    terms = 8
    while True:
        # |c_n| 4^-n <= weight z^(2n) / (2n)!, and these bounds at least halve from n = terms on
        first = weight * z ** (2 * terms) / factorial(2 * terms)
        if 2 * z * z <= (2 * terms + 1) * (2 * terms + 2) and first * (1 << 120) < 1:
            break
        terms += 1
    tail = 2 * first
    coeffs = transform_coefficients(x, delta, terms)
    quarter = Fraction(1, 4)
    # F(it) - F(0) = s R(s), s = t^2; if R >= 0 on [0, 1/4] the minimum is F(0) = c_0
    rest = coeffs[1:]
    lipschitz = sum(n * abs(c) * quarter ** (n - 1) for n, c in enumerate(rest) if n >= 1)
    if _nonnegative_on(rest, lipschitz, Fraction(0), quarter, 12):
        return coeffs[0] - tail
    lipschitz = sum(n * abs(c) * quarter ** (n - 1) for n, c in enumerate(coeffs) if n >= 1)
    lowest = None
    for i in range(grid + 1):
        point = ball.from_exact(quarter * i / grid)
        acc = ball.from_exact(coeffs[-1])
        for c in reversed(coeffs[:-1]):
            acc = ball.add(ball.mul(acc, point), ball.from_exact(c))
        value = ball.lower_fraction(acc)
        if lowest is None or value < lowest:
            lowest = value
    return lowest - lipschitz * quarter / (2 * grid) - tail


def least_pivot_direction(vector, size):
    """Rational x for which the float quadratic form is smallest among the LDL^T pivot directions.

    If A = L D L^T (floats, no pivoting) and d_k is the least entry of D, then x = L^(-T) e_k
    has x^T A x = d_k.  For a positive functional every such value is positive, so an
    enclosure of the form at x that lies below zero exposes wrong input data.  (Heuristic
    choice of x.)
    """
    a = gram_matrix(vector, size)
    low = [[0.0] * size for _ in range(size)]
    diag = [0.0] * size
    for j in range(size):
        d = a[j][j] - sum(low[j][k] ** 2 * diag[k] for k in range(j))
        diag[j] = d
        low[j][j] = 1.0
        if d == 0.0:
            break
        for i in range(j + 1, size):
            low[i][j] = (a[i][j] - sum(low[i][k] * low[j][k] * diag[k] for k in range(j))) / d
    k = min(range(j + 1), key=lambda i: diag[i])
    x = [0.0] * size
    x[k] = 1.0
    for i in range(k - 1, -1, -1):
        x[i] = -sum(low[m][i] * x[m] for m in range(i + 1, k + 1))
    return [Fraction(v) for v in x]


def certify(vector, size, delta, regularisation=1e-13):
    """Try to certify that the class has no exceptional newform.

    Returns a dict with 'x' (the rational coefficients), 'form' (the enclosure of S[g]),
    'floor' (a lower bound of F(it) on 0 <= t <= 1/2), 'bound' (a rational upper bound for
    the number of exceptional newforms, or None), 'audit' (the enclosure of S at the least
    pivot direction, which must be positive) and 'certified' (bound < 1, S[g] > 0, audit > 0).
    """
    x = candidate_coefficients(vector, size, delta, regularisation)
    form = quadratic_form(vector, x)
    floor = transform_lower_bound(x, delta)
    bound = None
    if floor > 0:
        bound = ball.upper_fraction(form) / (floor * floor)
    audit = quadratic_form(vector, least_pivot_direction(vector, size))
    certified = bound is not None and bound < 1 and form[0] > 0 and audit[0] > 0
    return {"x": x, "form": form, "floor": floor, "bound": bound, "audit": audit, "certified": certified}


def decimal_upper(value, digits=4):
    """A decimal string that is >= the Fraction value."""
    scale = 10 ** digits
    up = -((-value.numerator * scale) // value.denominator)
    sign = "-" if up < 0 else ""
    up = abs(up)
    return "%s%d.%0*d" % (sign, up // scale, digits, up % scale)
