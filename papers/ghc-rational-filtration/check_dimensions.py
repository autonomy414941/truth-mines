"""Independent, exact small-case checks for the rational-filtration paper.

The direct ranks use unnormalized jets at actual periods, with coefficient
expansion over Q. The recurrence and the dimension formula use no such jets.
Run with Python 3.10 or later. Nothing here is a proof of geometric support.
"""

from collections import defaultdict
from itertools import combinations_with_replacement, product
from math import comb, gcd, prod


def primitive(row):
    """Remove content without changing a rational row space."""
    d = gcd(*row.values())
    if d > 1:
        return {key: value // d for key, value in row.items()}
    return row


def rank(rows):
    """Sparse rational elimination with integer arithmetic and no rounding."""
    basis = {}
    for row in sorted(rows, key=len):
        row = primitive({key: value for key, value in row.items() if value})
        while row:
            k = min(row)
            if k not in basis:
                basis[k] = row
                break
            p = basis[k]
            g = gcd(row[k], p[k])
            a, b = p[k] // g, row[k] // g
            row = primitive({j: x for j in row.keys() | p.keys()
                             if (x := a * row.get(j, 0) - b * p.get(j, 0))})
    return len(basis)


def boxes(bounds):
    return tuple(product(*(range(v + 1) for v in bounds)))


def hasse_terms(bounds, c):
    """For each jet, list triples (monomial index, factor, remaining exponents)."""
    indices = boxes(bounds)
    for jet in indices:
        if sum(jet) >= c:
            continue
        terms = []
        for j, powers in enumerate(indices):
            if all(k >= t for k, t in zip(powers, jet)):
                factor = prod(comb(k, t) for k, t in zip(powers, jet))
                terms.append((j, factor, tuple(k - t for k, t in zip(powers, jet))))
        yield terms


def quartic_values(bounds):
    """Powers evaluated at i*(j+sqrt(2)), in the basis 1,sqrt(2),i,i*sqrt(2)."""
    out = {}
    for exps in boxes(bounds):
        a, b, h, k = 1, 0, 0, 0
        for j, e in enumerate(exps, start=1):
            for _ in range(e):
                a, b, h, k = -j * h - 2 * k, -h - j * k, j * a + 2 * b, a + j * b
        out[exps] = (a, b, h, k)
    return out


def moving_values(bounds):
    """Powers evaluated at z+i*j, in the basis z^s and i*z^s over Q."""
    out = {}
    for exps in boxes(bounds):
        coefficients = [(1, 0)]
        for j, e in enumerate(exps, start=1):
            for _ in range(e):
                new = [[0, 0] for _ in range(len(coefficients) + 1)]
                for t, (a, b) in enumerate(coefficients):
                    new[t][0] -= j * b
                    new[t][1] += j * a
                    new[t + 1][0] += a
                    new[t + 1][1] += b
                coefficients = new
        out[exps] = tuple(x for pair in coefficients for x in pair)
    return out


def direct_dimension(bounds, c, values):
    rows = []
    for terms in hasse_terms(bounds, c):
        coefficients = defaultdict(dict)
        for j, factor, remaining in terms:
            for r, value in enumerate(values[remaining]):
                if value:
                    coefficients[r][j] = value * factor
        rows.extend(coefficients.values())
    return prod(v + 1 for v in bounds) - rank(rows)


def coefficient_formula(bounds, c):
    n = sum(bounds)
    a = n - 2 * c
    if max(bounds) > 2 * a:
        return 0
    # P = product_i (1 + x + ... + x^{b_i}).
    p = [1]
    for v in bounds:
        q = [0] * (len(p) + v)
        for j, t in enumerate(p):
            for j2 in range(j, j + v + 1):
                q[j2] += t
        p = q
    d = n - c
    answer = 0
    for k in range(1 + d // (a + 1)):
        factor = 1 if k == 0 else -3 if k == 1 else 4 * (-1)**k
        answer += factor * sum(p[:d - k * (a + 1) + 1])
    return answer


def walk_count(bounds, c):
    """Count paths by endpoints. For all b_i=1 these are plain unit walks."""
    a = sum(bounds) - 2 * c
    if a < 0:
        return 0
    states = {0: 1}
    for b in bounds:
        new = defaultdict(int)
        for x, count in states.items():
            for y in range(x - b, x + b + 1, 2):
                if abs(y) <= a and abs(x + y) <= 2 * a - b:
                    new[y] += count
        states = new
    return sum(states.values())


def moving_count(bounds, c):
    """Level-a fusion paths, with final dimension as multiplicity."""
    a = sum(bounds) - 2 * c
    if a < 0:
        return 0
    states = {0: 1}
    for b in bounds:
        new = defaultdict(int)
        for h, count in states.items():
            for k in range(abs(h - b), min(h + b, 2 * a - h - b) + 1, 2):
                new[k] += count
        states = new
    return sum((h + 1) * count for h, count in states.items())


def check_equal(location, *values):
    if len(set(values)) != 1:
        raise ArithmeticError((location, values))


def verify():
    checked = 0
    translated = 0
    weighted = 0
    for r in range(1, 6):
        for bounds in combinations_with_replacement(range(1, 9), r):
            if sum(bounds) > 20:
                continue
            small = prod(v + 1 for v in bounds) <= 85
            v = quartic_values(bounds) if small else None
            moving = moving_values(bounds) if small else None
            for c in range(1, sum(bounds) // 2 + 1):
                predicted = coefficient_formula(bounds, c)
                check_equal((bounds, c), predicted, walk_count(bounds, c))
                weighted += 1
                if small:
                    check_equal((bounds, c), predicted, direct_dimension(bounds, c, v))
                    checked += 1
                    check_equal((bounds, c), moving_count(bounds, c),
                                direct_dimension(bounds, c, moving))
                    translated += 1
    print(f"Weighted coefficient and path checks: {weighted}")
    print(f"Quartic-period direct rational jet ranks: {checked}")
    print(f"Translated-period direct rational jet ranks: {translated}")
    print("n  quartic-period dimensions   translated-period dimensions")
    for n in range(2, 8):
        bounds = (1,) * n
        v1 = quartic_values(bounds)
        v2 = moving_values(bounds)
        d1, d2 = [], []
        for c in range(1, n // 2 + 1):
            d1.append(direct_dimension(bounds, c, v1))
            d2.append(direct_dimension(bounds, c, v2))
            check_equal((n, c), d2[-1], moving_count(bounds, c))
            check_equal((n, c), d1[-1], coefficient_formula(bounds, c), walk_count(bounds, c))
        check_equal((n, "quartic"), d1[0], 2**n - 4)
        check_equal((n, "translated"), d2[0], 2**n - 2 * n)
        if n % 2:
            check_equal((n, "last quartic"), d1[-1], 2**((n + 1) // 2))
            check_equal((n, "last translated"), d2[-1], 2)
        else:
            check_equal((n, "diagonal"), d1[-1], d2[-1], 0)
        print(n, " ", str(d1).ljust(27), d2)
    for n in range(2, 67):
        for c in range(1, n // 2 + 1):
            bounds = (1,) * n
            check_equal((n, c), coefficient_formula(bounds, c), walk_count(bounds, c))
    print("All exact checks passed.")


if __name__ == "__main__":
    verify()
