"""Exact checks for the tables and arithmetic in the covering-pencil note."""

from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm


def require(test, *where):
    if not test:
        raise ValueError(where)


@lru_cache(None)
def units(n):
    return tuple(g for g in range(1, n) if gcd(g, n) == 1)


def total(n, g, row):
    return sum(g * value % n for value in row)


def positive(n, x, y):
    return {g for g in units(n) if total(n, g, x + y) == 3 * n}


def pairs(n, x, y, tests):
    return {(i, j) for i, a in enumerate(x) for j, b in enumerate(y)
            if all(g * a % n + g * b % n >= n for g in tests)}


def disjoint(edges):
    return any(i != k and j != m for (i, j), (k, m) in combinations(edges, 2))


def valid(n, x, y):
    if not all(x + y):
        return False
    return {(total(n, g, x), total(n, g, y))
            for g in units(n) if g % 3 == 1} == {(n, 2*n), (2*n, n)}


def lists(n, v, case):
    e = n // 6
    u = (4*e - v) % n
    x = {
        1: (-u, -u, -2*v, 2*e),
        2: (-u, e-u, -2*v, e),
        3: (-u, -u, e-2*v, e),
        4: (-2*u, -2*v, e, e),
        5: (-u, -u, -u, -3*v),
    }[case]
    return tuple(a % n for a in x), (u, v, e, e)


def check_graph(n, x, y, case):
    require(valid(n, x, y), n, x, y)
    tests = positive(n, x, y)
    require(tests == {g for g in units(n) if g % 3 == 1}, n, x, y)
    # The first four residues correspond to the four marks on x.
    # The last two y-marks each have deg(f) unramified preimages.
    u, v, e, _ = y
    marks = {1: (u, u, 2*v, 0), 2: (u, u, 2*v, 0),
             3: (u, u, 2*v, 0), 4: (2*u, 2*v, 0, 0),
             5: (u, u, u, 3*v)}[case]
    entries = tuple((a+b) % n for a, b in zip(x, marks)) + y[2:] * (3 if case == 5 else 2)
    nz = sorted(a for a in entries if a)
    require(nz == ([e]*4 + [2*e] if case == 1 else [e]*6), n, case, nz)
    require({total(n, g, entries) for g in tests} == {n}, n, entries)
    return pairs(n, x, y, tests)


def orders(k):
    """Enumerate phi(q)/2^omega(q) <= k with 2 processed first."""
    primes = [p for p in range(2, 4*k + 2)
              if all(p % a for a in range(2, p))]

    def visit(i, q, budget):
        if i == len(primes):
            if q > 1:
                yield q
            return
        p = primes[i]
        yield from visit(i+1, q, budget)
        rest = 2*budget // (p-1)
        while rest:
            q *= p
            yield from visit(i+1, q, rest)
            rest //= p

    result = sorted(visit(0, 1, k))
    require((len(result), max(result)) == {6: (64, 420), 12: (137, 840),
                                             3: (29, 210)}[k], k)
    return result


CASES = {
    1: [(12, 3), (18, 1), (18, 2), (24, 5), (30, 2), (30, 3), (60, 11)],
    3: [(12, 3), (18, 2), (18, 4), (24, 5), (30, 3), (30, 4), (30, 11),
        (42, 4), (42, 5), (42, 6), (60, 11)],
    4: [(30, 4)],
    5: [(12, 3), (30, 3)],
}


def finite():
    checked = 0
    for case, expected in CASES.items():
        passed, direct = [], []
        for q in orders({1: 6, 3: 12, 4: 3, 5: 6}[case]):
            n = lcm(6, q)
            tests = [g for g in units(n) if g % 3 == 1]
            for a in units(q):
                v = a * (n//q)
                if v != min(g*v % n for g in tests):
                    continue
                checked += 1
                x, y = lists(n, v, case)
                if valid(n, x, y):
                    edges = check_graph(n, x, y, case)
                    (direct if disjoint(edges) else passed).append((n, v))
        require(sorted(passed) == expected, case, passed)
        require(direct == ([(12, 5)] if case in (1, 3) else []), case, direct)
    return checked


def displayed():
    # First two entries are N and Nv. Include independently typed numerator lists.
    rows = [
        (12, 3, (7, 7, 6, 4), (5, 3, 2, 2), {7}),
        (18, 1, (7, 7, 16, 6), (11, 1, 3, 3), {13}),
        (18, 2, (8, 8, 14, 6), (10, 2, 3, 3), {7}),
        (24, 5, (13, 13, 14, 8), (11, 5, 4, 4), {13, 19}),
        (30, 2, (12, 12, 26, 10), (18, 2, 5, 5), {13}),
        (30, 3, (13, 13, 24, 10), (17, 3, 5, 5), {7, 19}),
        (60, 11, (31, 31, 38, 20), (29, 11, 10, 10), {31, 37, 43, 49}),
    ]
    for n, v, x, y, active in rows:
        require(lists(n, v, 1) == (x, y), n, x, y)
        require(check_graph(n, x, y, 1) == {(0, 0), (1, 0)}, n, x, y)
        require(active == {g for g in positive(n, x, y) if total(n, g, y) == 2*n},
                n, x, y)
    require(sorted(lists(12, 3, 5)[0]) == [3, 7, 7, 7])
    count = 0
    for n in range(18, 1201, 6):
        if n % 5 == 0:
            continue
        x, y = lists(n, 1, 2)
        require(x == (n//3+1, n//2+1, n-2, n//6), n, x)
        require(not disjoint(check_graph(n, x, y, 2)), n, x, y)
        count += 1
    return len(rows), count

def negative():
    left = [(4, 26, 44, 46), (8, 28, 42, 42), (8, 32, 40, 40)]
    right = [(3, 27, 45, 45), (3, 33, 42, 42), (6, 30, 42, 42),
             (9, 21, 45, 45), (9, 36, 36, 39), (18, 30, 36, 36)]
    count = 0
    for z in left + right:
        require(all((total(60, g, z) == 120) == (g % 5 in (1, 4))
                    for g in units(60)), z)
    for x, row, m in product(left, right, units(60)):
        if m % 5 in (1, 4):
            continue
        y = tuple(m * a % 60 for a in row)
        tests = positive(60, x, y)
        require({g % 3 for g in tests} == {1, 2}, x, y)
        require({(total(60, g, x), total(60, g, y)) for g in tests}
                == {(60, 120), (120, 60)}, x, y)
        require(not disjoint(pairs(60, x, y, tests)), x, y)
        count += 1
    for k, side in [(3, left[2]), (4, right[0])]:
        orbit = {tuple(sorted(m * a % 60 for a in side)) for m in units(60)}
        for m, sign in product(range(1, 5), units(k)):
            c = (60//k)*sign
            z = ((12*m-c) % 60, (-12*m-c) % 60, c, c)
            require(tuple(sorted(z)) in orbit, k, z)
    return count


if __name__ == "__main__":
    print("finite profiles", finite())
    rows, conductors = displayed()
    print("displayed quadratic rows", rows, "unbounded family samples", conductors)
    print("negative tests up to simultaneous conjugation", negative())
