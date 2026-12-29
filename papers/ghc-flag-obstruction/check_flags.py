"""Exact checks for the flag criterion. No external packages required."""
from functools import lru_cache
from itertools import combinations_with_replacement as multisets
from math import comb


def equal(actual, expected):
    if actual != expected:
        raise ArithmeticError((actual, expected))


def threshold(n, ds, u):
    """Difference delta_u - (m - 2u), tested in the factorial description."""
    m = n - len(ds)
    direct = (u + 1) * (n - u) - sum(comb(d + u, u) for d in ds) - (m - 2 * u)
    folded = u * (m - u + 1) - sum(
        comb(j + u - 1, u - 1) for d in ds for j in range(2, d + 1)
    )
    equal(direct, folded)
    return direct


def plane_value(n, ds):
    """Compute the pure coefficient after cutting by plane Pluecker hyperplanes."""
    k = threshold(n, ds, 2)
    if k < 0:
        return 0
    c = n - sum(ds)
    p = [comb(k, i) for i in range(k + 1)]
    for d in ds:
        for j in range(1, d + 1):
            for a in range(d - j + 1):
                p = [j * x + a * y for x, y in zip(p + [0], [0] + p)]
    while p[-1] == 0:
        p.pop()
    equal(len(p), 2 * c - 1)
    equal(p, p[::-1])
    equal(p[c] < p[c - 1], True)
    return p[c] - p[c - 1]


@lru_cache(None)
def covers(w):
    """All right transpositions increasing length by one, in zero-based notation."""
    result = []
    for i, x in enumerate(w):
        upper = len(w)
        for j in range(i + 1, len(w)):
            if x < w[j] < upper:
                upper = w[j]
                v = list(w)
                v[i], v[j] = v[j], v[i]
                result.append((i, j, tuple(v)))
    return result


def multiply(poly, exponents):
    """Monk multiplication by the sum of e_i X_i."""
    result = {}
    for w, coefficient in poly.items():
        for i, j, v in covers(w):
            change = exponents[i] - exponents[j]
            if change:
                result[v] = result.get(v, 0) + change * coefficient
    return {v: x for v, x in result.items() if x}


def initial(n, c):
    """Pullback of the class dual to the one-row partition c."""
    first = n - 1 - c
    return {(first, n) + tuple(i for i in range(n) if i != first): 1}


def generators(n, ds, variables):
    """Monomials by equation, with immediate predecessors coded as bits."""
    result = []
    for d in ds:
        positions = {}
        for term in multisets(range(variables), d):
            if term[-1] < 2:
                continue
            mask = 0
            for i, x in enumerate(term):
                if x == 0 or (i and x == term[i - 1]):
                    continue
                predecessor = term[:i] + (x - 1,) + term[i + 1:]
                if predecessor[-1] >= 2:
                    mask |= 1 << positions[predecessor]
            positions[term] = len(result)
            result.append((mask, tuple(term.count(i) for i in range(n + 1))))
    return result


def count_products(n, ds, variables):
    """Count nonzero products, pruning only zero products or excessive degrees."""
    c = n - sum(ds)
    extra = variables - 2
    limit = c + 1 + sum(n - 2 - i for i in range(extra))
    gens = generators(n, ds, variables)

    def visit(start, chosen, degree, poly):
        if not poly:
            return 0
        if min(poly.values()) < 0:
            raise ArithmeticError((n, ds, chosen, poly))
        count = 1
        if degree < limit:
            for j in range(start, len(gens)):
                required, exponent = gens[j]
                if not required & ~chosen:
                    count += visit(j + 1, chosen | (1 << j), degree + 1,
                                   multiply(poly, exponent))
        return count

    return visit(0, 0, 0, initial(n, c))


def check():
    trials = cuts = 0
    for length in range(1, 5):
        for ds in multisets(range(2, 9), length):
            for c in range(2, 13):
                n = sum(ds) + c
                for u in range(1, min((n - length - 1) // 2, c // 2 + 1) + 1):
                    threshold(n, ds, u)
                    trials += 1
                if n - length > 4 and threshold(n, ds, 2) >= 0:
                    plane_value(n, ds)
                    cuts += 1
    print("threshold identities", trials, "strict plane signs", cuts)
    for ds, expected in [((5,), (30, 793, 11057)), ((2, 4), (61, 1942, 30908))]:
        counts = tuple(count_products(10, ds, i) for i in range(3, 6))
        equal(counts, expected)
        print("n = 10", ds, "nonzero products with 3 to 5 variables", counts)
    for n, ds, value in [
        (6, (3,), -30), (8, (4,), -2688), (10, (5,), 0),
        (10, (2, 4), 0), (11, (5,), -4620960), (11, (2, 4), -14112)
    ]:
        poly = initial(n, n - sum(ds))
        for _, exponent in generators(n, ds, 3):
            poly = multiply(poly, exponent)
        equal(list(poly.values()), [value] if value else [])
        equal(plane_value(n, ds), value)
        print("plane flag", n, ds, value)


if __name__ == "__main__":
    check()
