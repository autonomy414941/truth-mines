"""Exact rational certificate for the exponent in Simkin's n-queens theorem."""

import argparse
from functools import lru_cache
import json
from pathlib import Path

from flint import fmpq as Q, fmpq_poly as Poly


# The input polynomials are in local coordinates on [-1, 1].
SCALE = 10**60
DIGITS = 65
PREFIX = 194400102260000149077907968640643615844077869593230107492567634699


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def norm(p):
    """Coefficient l1 bound on the local interval."""
    return sum(map(abs, p.coeffs()))


def mean(p):
    primitive = p.integral()
    return (primitive(1) - primitive(-1)) / 2


def log_mean(p, floor):
    """Enclose the mean of log p. Check the derivative error as a polynomial."""
    require(p[0] - norm(p - p[0]) > floor, "factor lower bound failed")
    scale = 10**110
    # Compute log p(0) = 2 atanh t, rounding down each summand.
    t = (p[0] - 1) / (p[0] + 1)
    power = t
    total = 0
    count = 360
    for i in range(count):
        total += (2 * scale * power / (2 * i + 1)).floor()
        power *= t * t
    center = Q(total, scale)
    error = Q(count, scale) + 2 * abs(power) / (1 - t * t)

    # Generate a polynomial h close to p'/p by coefficient division.
    v = p.numer()
    coeffs = []
    for j in range(220):
        s = (j + 1) * scale * v[j + 1]
        s -= sum(v[i] * coeffs[j - i] for i in range(1, min(j, v.degree()) + 1))
        coeffs.append(s // v[0])
    h = Poly(coeffs) / scale
    # Only this a posteriori test matters, regardless of how h was found.
    error += norm(p.derivative() - p * h) / floor
    return center + mean(h.integral()), error


def lagrange_basis(n):
    """Interior rational nodes with their exact cardinal polynomials."""
    nodes = [Q(2 * j + 1 - n, n) for j in range(n)]
    product = Poly([1])
    for u in nodes:
        product *= Poly([-u, 1])
    for u in nodes:
        p, rem = divmod(product, Poly([-u, 1]))
        require(not rem and p(u) != 0, "invalid interpolation basis")
        yield u, p / p(u)


def even_profile(pieces):
    """Evaluate the even extension in units of one panel (domain [-m, m])."""
    @lru_cache(maxsize=16384)
    def compose(i, center, slope):
        return pieces[i](Poly([center, slope]))

    def pullback(z):
        # z is affine in the inner integration variable on [-1, 1].
        if z[0] < 0:
            z = -z
        i = int(z[0].floor())
        require(0 <= i < len(pieces) and i <= z[0] - abs(z[1])
                and z[0] + abs(z[1]) <= i + 1, "unresolved panel crossing")
        return compose(i, 2 * (z[0] - i) - 1, 2 * z[1])

    return pullback


def residual(a, b, m, x, row):
    """At fixed rational x, integrate the inner slice exactly in panel units."""
    end = Q(m) if row else m - x
    # This common refinement contains all breaks from y, (x +/- y)/2
    # and x +/- y, including the sign changes.
    cuts = {Q(0), end}
    for shift in (-x, Q(0), x):
        for k in range(-m, 2 * m + 1):
            t = shift + k
            if 0 < t < end:
                cuts.add(t)
    cuts = sorted(cuts)
    total = Q(0)
    for left, right in zip(cuts, cuts[1:]):
        y = Poly([(left + right) / 2, (right - left) / 2])
        if row:
            line = a(y) * b((x + y) / 2) * b((x - y) / 2)
        else:
            line = b(y) * a(x + y) * a(x - y)
        total += (right - left) * mean(line)
    if row:
        return a(Poly([x]))[0] * total / m - 1
    return b(Poly([x]))[0] * (1 + total / m) - 1


def moments(a, b, m, grid, row):
    """Recover each residual polynomial, bounding its maximum and mean square."""
    first = second = Q(0)
    for i in range(2 * m):
        # On (i/2,(i+1)/2) the sorted order of the cuts is constant.
        p = sum(residual(a, b, m, (2 * i + 1 + u) / 4, row) * card
                for u, card in grid)
        require(norm(p) < Q(1, 1000), "residual too large for positivity")
        first += mean(p)
        second += mean(p * p)
    return first / (2 * m), second / (2 * m)


def enclosure(rows, diagonals):
    m = len(rows)
    require(m > 0 and len(diagonals) == m, "inconsistent panel counts")
    degree = max(p.degree() for p in rows + diagonals)
    mean_b = sum(mean(p) for p in diagonals) / m
    center = 5 - 4 * mean_b
    error = Q(0)
    for panels, floor, weight in [(rows, Q(1), 2), (diagonals, Q(1, 10), 4)]:
        for p in panels:
            value, radius = log_mean(p, floor)
            center += weight * value / m
            error += weight * radius / m

    a, b = even_profile(rows), even_profile(diagonals)
    grid = list(lagrange_basis(4 * degree + 2))
    r, r2 = moments(a, b, m, grid, True)
    d, d2 = moments(a, b, m, grid, False)
    # The total mass of the proposed density can be read in both directions.
    require(1 + r == 2 * (1 + d - mean_b),
            "row and diagonal masses disagree")
    # Subtract the excess mass of F, then apply the quadratic gap bound.
    center -= r
    return center - error, center + error + 280 * r2 + 80 * d2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--perturb", action="store_true")
    args = parser.parse_args()
    data = json.loads(Path("profiles.json").read_text(encoding="utf-8"))
    rows = [Poly(cs) / SCALE for cs in data["rows"]]
    diagonals = [Poly(cs) / SCALE for cs in data["diagonals"]]
    if args.perturb:
        diagonals[0] += Q(1, 100)
    low, high = enclosure(rows, diagonals)
    require(Q(PREFIX, 10**DIGITS) < low <= high < Q(PREFIX + 1, 10**DIGITS),
            "claimed decimal interval not certified")
    print(f"PASS: {PREFIX} < 10^{DIGITS} alpha < {PREFIX + 1}")


if __name__ == "__main__":
    main()
