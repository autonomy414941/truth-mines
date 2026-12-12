"""Exact product-to-sum replay of the finite additive basis certificates."""

import json
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path


D = 10**8
UNIT = 10**6
DELTA = Q(41, 10**9)
TAU = Q(63661977236758, 10**14)  # approximation to 2/pi


def require(condition):
    if not condition:
        raise ValueError("invalid proof")


def validate(node):
    if type(node) is list:
        for value in node:
            validate(value)
    else:
        require(type(node) is int)


# A monomial is a sorted tuple of variable indices. Positive is cosine,
# negative is sine. The empty tuple is the constant monomial.
def add(poly, terms, scale):
    for key, coefficient in terms.items():
        poly[key] += scale * coefficient


def linear(j, phase, offset=0):
    return {(): offset, (j,): 1, (-j,): phase}


def product(left, right):
    poly = defaultdict(int)
    for x, a in left.items():
        for y, b in right.items():
            poly[tuple(sorted(x + y))] += a * b
    return poly


def trig(a, b):
    """Terms of twice the product of two real harmonics, indexed as above."""
    if a >= 0 and b >= 0:
        return [(a + b, 1), (abs(a - b), 1)]
    if a < 0 and b < 0:
        return [(abs(a - b), 1), (-a - b, -1)]
    s, c = -min(a, b), max(a, b)
    return [(-s - c, 1)] + ([(-abs(s - c), 1 if s > c else -1)] if s != c else [])


def square_series(rows, h, weight):
    """Coefficients of a weighted sum of squares. Weight 0 denotes cos(0)."""
    coeff = defaultdict(int)
    for row in rows:
        require(len(row) == 2 * h + 1)
        for i, a in enumerate(row):
            for j, b in enumerate(row):
                for f, u in trig(i - h, j - h):
                    for g, v in trig(f, weight):
                        coeff[g] += a * b * u * v
    return {f: Q(a, 4 * D**2) for f, a in coeff.items()}


def check_bound(goal, proof, intervals, lam, n, restricted):
    """Prove goal >= 0 using only the already verified intervals."""
    blocks, disks, tangents, cuts = proof
    require(len(blocks) == 3 + n + 2 * restricted and len(disks) == n)
    r = 1 - lam
    d = {j: (lam * TAU / j if j % 2 else 0) for j in range(1, n + 1)}
    mu = {0: {(): 1}}
    surplus = {0: {(): r}}
    for j in range(1, n + 1):
        mu[j], mu[-j] = {(j,): 1}, {(-j,): 1}
        surplus[j] = {(j, j): 1, (-j, -j): -1}
        surplus[-j] = {(-j, j): 2, (): -d[j]}

    residual = defaultdict(int, goal)
    excess = defaultdict(int)
    tests = [(0, mu, 0), (1, mu, -1), (2, surplus, 0)]
    if restricted:
        tests += [(3 + n, mu, 1), (4 + n, surplus, -1)]
    for index, moments, weight in tests:
        series = square_series(blocks[index], n // 2 - abs(weight), weight)
        for f, a in series.items():
            add(residual, moments[f], -a)
            if moments is surplus:
                excess[f] += a
    cost = sum(map(abs, excess.values())) * DELTA

    for j in range(1, n + 1):
        for a, b, c in blocks[2 + j]:
            p = {(-j,): a, (): b, (j,): c}
            add(residual, product(p, p), -Q(1, D**2))
        t = Q(disks[j - 1], D)
        require(t >= 0)
        add(residual, {(): r + d[j], (j, j): -1, (-j, -j): -1}, -t)
        cost += t * 2 * DELTA

    for j, hundredths, multiplier in tangents:
        require(1 <= j <= n and multiplier >= 0)
        p, t = Q(hundredths, 100), Q(multiplier, D)
        add(residual, {(): r*r + p*p - d[j]**2, (-j, j): 4*d[j],
                       (j, j): -2*p, (-j, -j): -2*p}, -t)
        cost += t * 5 * DELTA

    for index, multiplier in cuts:
        require(0 <= index < len(intervals) and multiplier >= 0)
        add(residual, intervals[index], -Q(multiplier, D))

    # Each nonconstant monomial has modulus at most one.
    margin = residual.pop((), 0) - sum(map(abs, residual.values())) - cost
    if margin <= 0:
        raise ValueError(f"insufficient margin, {margin}")
    return margin


def replay(name, lam, n, restricted):
    steps = json.loads(Path(__file__).with_name(name + ".json").read_text())
    validate(steps)
    require(steps and n == 12 and Q(7, 10) <= lam <= 1)
    intervals = []
    margins = []
    for i, (j, phase, a, b, lower, upper) in enumerate(steps):
        require(1 <= j <= n and phase in (-1, 1))
        lo, hi = Q(a, UNIT), Q(b, UNIT)
        left = linear(j, phase, -lo)
        right = {(): hi, (j,): -1, (-j,): -phase}
        try:
            for goal, proof in [(left, lower), (right, upper)]:
                margins.append(check_bound(goal, proof, intervals, lam, n, restricted))
        except ValueError as exc:
            raise ValueError(f"{name}, step {i}") from exc
        require((lo > hi) == (i == len(steps) - 1))
        intervals.append(product(left, right))
    print(f"{name} at lambda={lam}, {len(margins)} bounds, "
          f"margin >= {int(min(margins) * 10**9)} / 10^9, final {lo} > {hi}")


if __name__ == "__main__":
    replay("unrestricted", Q(217, 250), 12, False)
    replay("restricted", Q(199, 250), 12, True)
