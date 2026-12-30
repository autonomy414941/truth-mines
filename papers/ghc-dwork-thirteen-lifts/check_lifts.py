"""Verify monomial and quadratic-map certificates for Dwork characters.

Uses integer operations only. Each example records the character exponents
on (X_i,Y_i) followed by the rows defining the surface, with the product
map in the first row. No search or algebra system is required.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import factorial, gcd, prod


def check(condition, *context):
    if not condition:
        raise ArithmeticError(*context)


def dot(x, y):
    return sum(i * j for i, j in zip(x, y))


def det(rows):
    if not rows:
        return 1
    return sum((-1) ** i * a * det([r[:i] + r[i+1:] for r in rows[1:]])
               for i, a in enumerate(rows[0]) if a)


def adjugate(rows):
    n = len(rows)
    return [[(-1) ** (i + j) * det([r[:i] + r[i+1:]
                                    for r in rows[:j] + rows[j+1:]])
             for j in range(n)] for i in range(n)]


def rank(rows, p=0):
    a = [list(row) for row in rows]
    k = 0
    for i in range(len(a[0])):
        for j in range(k, len(a)):
            if (a[j][i] % p if p else a[j][i]):
                break
        else:
            continue
        a[k], a[j] = a[j], a[k]
        for j in range(k + 1, len(a)):
            row = [t * a[k][i] - s * a[j][i] for s, t in zip(a[k], a[j])]
            a[j] = [x % p for x in row] if p else row
        k += 1
    return k


def subgroup(u, a):
    # All integral column combinations of U modulo a.
    group = {(0,) * len(u)}
    for column in zip(*u):
        v = tuple(i % a for i in column)
        if v in group:
            continue
        larger = set(group)
        while v not in group:
            larger.update(tuple((i + j) % a for i, j in zip(x, v)) for x in group)
            v = tuple((i + j) % a for i, j in zip(v, column))
        group = larger
    return group


def bary(v):
    return tuple(z for a, b in zip(v[::2], v[1::2]) for z in (a, b, -a-b))


def check_minor_system(c, fixed, free, w, modulus):
    """Check all integral translates at one independent choice of rows."""
    choice = fixed + free
    matrix = [c[i] for i in choice]
    d = det(matrix)
    if not d:
        return 0
    a = abs(d)
    sign = 1 if d > 0 else -1
    cols = list(zip(*adjugate(matrix)))
    u = [tuple(sign * dot(row, col) for col in cols) for row in c]
    # Fixed equalities do not move. Free constraints move by successive
    # infinitesimals. Only the leading nonzero entry matters.
    signs = [next((x for x in row[len(fixed):] if x), 0) for row in u]
    sub = [w[i] for i in choice]
    f = [a * x - dot(row, sub) for x, row in zip(w, u)]
    group = subgroup(u, a)
    check(len(group) <= a, "denominator index")
    den = a * modulus
    return u, signs, f, group, den


def check_sum(c, omit, w, modulus, units):
    """Count lifts at all bases, excluding an interior witness."""
    r = len(c[0])
    fixed_rows = tuple(3*i+j for i in omit for j in range(3))
    fixed = ()
    for i in fixed_rows:
        if rank([c[j] for j in fixed + (i,)]) > len(fixed):
            fixed += (i,)
    check(len(fixed) >= len(omit) - 2, "dominance", omit)
    if len(fixed) != len(omit):
        return 0
    rows = tuple(j for j in range(len(c)) if j not in fixed_rows)
    tested = 0
    for free in combinations(rows, r - len(fixed)):
        data = check_minor_system(c, fixed, free, w, modulus)
        if not data:
            continue
        _, signs, f, group, den = data
        for g in group:
            for m in units:
                tested += 1
                z = [(m*x + modulus*y) % den for x, y in zip(f, g)]
                if any(z[i] for i in fixed_rows):
                    continue
                for j in range(0, len(rows), 3):
                    level = 0
                    for i in rows[j:j+3]:
                        if z[i]:
                            level += z[i]
                        elif signs[i] < 0:
                            level += den
                        elif not signs[i]:
                            level += 2 * den
                    if level != den:
                        break
                else:
                    raise ArithmeticError("interior point", omit, fixed, free, m, g)
    check(tested > 0, "missing basis")
    return tested


def surface(w, rows, modulus):
    d = len(w) // 2
    check(len(w) == 2*d and len(rows) == d-2)
    check(all(len(row) == 2*d for row in rows))
    check(rank(rows) == len(rows))
    # In all prime examples the cover is constant on each connected
    # translate of the monomial kernel. Check the entire surface there.
    if modulus == 13 and rank(rows + [w], modulus) == len(rows) == rank(rows, modulus):
        units = [0]
    else:
        units = [i for i in range(1, modulus) if gcd(i, modulus) == 1]
    c = list(zip(*(bary(row) for row in rows)))
    out = Counter()
    for k in range(d+1):
        for omit in combinations(range(d), k):
            n = check_sum(c, omit, bary(w), modulus, units)
            if n:
                out["full" if not k else "partial"] += 1
                out["lifts"] += n
    return out, units


def end_data(w, t, n):
    # Exponents at zero minus inverse infinity, in denominator 2n.
    f = Counter()
    inertia = Counter()
    for a, b, i, j in zip(w[::2], w[1::2], t[::2], t[1::2]):
        if (i, j) == (1, 0):
            check(b % n)
            f[2*a % (2*n)] += 1
            f[2*(a+b) % (2*n)] -= 1
            inertia[2*b % (2*n)] += 1
        else:
            check(i == j and abs(i) == 1)
            f[2*i*a % (2*n)] += i
            f[2*i*b % (2*n)] += i
            f[i*(a+b) % (2*n)] -= i
            f[(i*(a+b)+n) % (2*n)] -= i
            inertia[n] += 1
    check(all(inertia[i] == inertia[-i % (2*n)] for i in range(2*n)))
    check(2*n % P == 0)
    e = 2*n // P
    check(all(not f[i] for i in range(2*n) if i % e))
    return tuple(f[i*e] for i in range(P))


P = 13


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


def negate(a):
    return tuple(-x for x in a)


def jumps(a, b):
    return tuple(a.count(i) - b.count(i) for i in range(P))


def orbit(d):
    return {tuple(d[(u * j + k) % P] for j in range(P))
            for u in range(1, P) for k in range(P)}


def dimension(d):
    weight = factorial(P) * len(orbit(d))
    divisor = P * prod(factorial(x + 1) for x in d)
    check(weight % divisor == 0)
    return (weight // divisor) * d.count(-1)


def hodge(d):
    values = []
    for u in range(1, P):
        for j, x in enumerate(d):
            if x == -1:
                k = sum(((i - j) * u % P) * (a + 1) for i, a in enumerate(d))
                check(k % P == 0)
                values.append(k // P - 1)
    return min(values)


def basic_blocks():
    pairs = list(combinations_with_replacement(range(P), 2))
    small = {jumps(a, b) for a in pairs for b in pairs
             if a != b and (sum(a) - sum(b)) % P == 0}
    large = set()
    for a in combinations(range(P), 3):
        b = [(sum(a) - 2 * x) % P for x in a]
        if not set(a) & set(b):
            d = jumps(a, b)
            large.update((d, negate(d)))
    print("two-letter and three-letter blocks", len(small), len(large))
    return small | large


REMAINING = (
    "6200120000011", "6200111000020", "5301100100020", "5300120000020",
    "5300102000200", "5300020020100", "4402000100020", "4400200011100",
    "4211100001201", "4210011020110", "4202100002101", "4201200101011",
    "4201111000120", "3311100010201", "3311001100210", "3310200011101",
    "3310111000120", "3310102000210", "3310020020110", "3310011020200",
    "3303000100030", "3302100002110", "3302001101110", "3301200011110",
    "3301101020200", "3221010020020", "3221002001020", "3220120000120",
    "3220102002001", "3220021010020", "3220020021010", "3211200110020",
    "3210220010020", "3210200002012", "3210200001202", "3202200102010",
    "3202010010202", "3201220100020", "2222100200020", "2222100020200",
)


EXAMPLES = [
    [
        (1, 7, 3, 10, 5, 2, 11, 11, 0, 0, 1, 4),
        (-1, -1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 1),
        (0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, -1),
        (0, 2, 2, 0, -1, 0, -1, 0, -1, -1, -1, -1),
        (2, 2, 0, 0, -2, 1, -1, -1, 0, 0, -2, 0),
    ],
    [
        (1, 6, 5, 8, 0, 10, 1, 3, 0, 6, 2, 11),
        (-1, -1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 1),
        (0, 1, 1, -1, 0, 0, -2, 1, 0, -1, 0, 0),
        (0, 2, 1, 1, -3, 1, -1, 0, -1, -1, -1, -1),
        (-1, 1, -1, 1, -3, 0, 1, -2, 0, 0, 1, -1),
    ],
    [
        (3, 8, 5, 6, 0, 3, 1, 10, 0, 2, 6, 9),
        (-1, -1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 1),
        (0, 0, 0, 0, 2, -1, 0, 1, 0, 0, 0, 0),
        (0, 2, 2, 0, -1, 0, -1, 0, -2, 0, -1, -1),
        (-2, 2, 0, 0, -1, 0, 0, 0, -1, 1, -1, 1),
    ],
    [
        (2, 7, 5, 8, 6, 11, 0, 0, 0, 9, 1, 3),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
        (0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 1, -1),
        (1, -3, 0, 0, 3, -1, 0, 0, -4, 2, -2, 4),
    ],
    [
        (1, 6, 4, 7, 5, 10, 0, 2, 0, 11, 1, 5),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
        (0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 1, -1),
        (-3, -5, 0, -7, -2, -4, 0, 0, 1, 5, 9, -1),
    ],
    [
        (3, 10, 4, 9, 1, 6, 5, 7, 0, 0, 2, 11),
        (-1, -1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 1),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
        (0, 2, 1, 1, -2, 0, -2, 0, -1, -1, -1, -1),
        (-4, 0, 0, 0, -1, 3, 1, -3, 2, 2, 3, 1),
    ],
    [
        (1, 11, 5, 7, 6, 8, 0, 1, 0, 1, 3, 9),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0),
        (0, 2, 1, 1, 1, 1, 0, -2, -1, -1, -2, 0),
        (0, -2, -2, 0, -1, 1, 1, 1, 7, 0, 3, -3),
    ],
    [
        (1, 11, 2, 6, 4, 8, 0, 1, 0, 1, 8, 10),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0),
        (0, 2, 1, 1, 1, 1, -2, 0, -1, -1, -2, 0),
        (0, -2, 1, -1, 0, -2, 3, -1, -2, 0, -1, 1),
    ],
    [
        (0, 5, 0, 6, 1, 7, 4, 12, 10, 1, 12, 8),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, -1, 1, 0, 0, -1, 0, 0, 0),
        (0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 2, -1),
        (1, 1, 4, -3, -4, 3, -3, 1, 0, -1, 1, -1),
    ],
    [
        (1, 4, 2, 10, 6, 9, 0, 1, 0, 8, 1, 10),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 2, 0, 2, 1, 0, -1, -1, -2, 0, 0, -1),
        (0, 2, 0, 0, 0, 2, -2, 0, -1, -1, -1, -1),
        (0, 2, -2, 0, -1, 0, -1, 0, -2, 0, 1, 0),
    ],
    [
        (0, 6, 1, 4, 2, 7, 3, 9, 7, 3, 11, 10),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, 0),
        (0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0),
        (-2, -1, -1, 0, 0, 1, 1, 0, -2, 3, 0, -3),
    ],
    [
        (0, 11, 1, 8, 2, 5, 3, 2, 8, 11, 10, 2),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, 0, 0, 0, 1, -1, -1, 1, 0, 0),
        (0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, -1),
        (4, -1, 6, -3, 0, 3, 2, 0, 0, 0, 0, 1),
    ],
    [
        (0, 5, 0, 6, 1, 7, 4, 12, 9, 1, 12, 8),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, -1, 1, 0, 0, 1, 0, 0, 0),
        (0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 2, -1),
        (2, -1, -4, 4, 2, -4, -2, 1, 0, -1, -2, 1),
    ],
    [
        (0, 2, 0, 6, 1, 9, 4, 4, 5, 7, 11, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, 0, 0, -1, 0, -1, 1, 0, 0),
        (0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, -1),
        (0, -1, 2, 0, 4, -3, -4, 3, 0, 0, 0, 1),
    ],
    [
        (0, 2, 0, 11, 1, 3, 3, 3, 10, 10, 12, 10),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1),
        (0, 0, 1, 0, 1, 1, 1, 0, 1, -1, 1, 0),
        (-3, -1, 0, 1, -2, 0, -3, 0, 0, 0, -1, 0),
    ],
    [
        (0, 2, 0, 6, 0, 7, 1, 10, 2, 3, 10, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0),
        (0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 2, -1),
        (-4, -1, -1, 0, 0, 0, 4, -3, -5, 3, 0, 1),
    ],
    [
        (0, 1, 0, 4, 0, 9, 1, 2, 1, 11, 8, 12),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0),
        (0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 0),
        (0, 4, 0, 3, 0, 0, 4, -5, 4, 5, 6, -4),
    ],
    [
        (0, 2, 0, 5, 0, 6, 1, 7, 2, 8, 4, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0),
        (0, 0, 1, -1, 0, 0, 0, 0, -1, 1, -1, 0),
        (-3, 6, -1, 0, 0, 2, 0, -2, 1, 0, 7, -6),
    ],
    [
        (1, 5, 4, 11, 6, 6, 0, 1, 0, 7, 0, 11),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
        (-1, 0, 3, -5, -3, -3, -2, 0, -2, 3, -2, 0),
    ],
    [
        (0, 2, 0, 11, 1, 4, 1, 6, 2, 7, 10, 9),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0),
        (0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1),
        (-2, 4, 6, -4, 0, 0, 0, -1, 2, 1, 0, -3),
    ],
    [
        (0, 2, 0, 5, 1, 3, 1, 8, 2, 10, 10, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0),
        (0, 2, 0, 0, -4, 3, 1, 0, 2, -3, 2, -2),
    ],
    [
        (0, 3, 0, 5, 1, 8, 1, 10, 4, 2, 9, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0),
        (0, 1, 1, 0, 1, 0, 1, -1, 1, 0, 1, 0),
        (0, -2, -4, 0, -8, 0, 0, 2, -3, -2, -8, 2),
    ],
    [
        (1, 1, 4, 10, 5, 6, 0, 11, 0, 12, 1, 1),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
        (0, 0, 1, 0, 0, 0, 0, 0, -1, 0, -1, 1),
        (0, 0, -2, -1, 1, -2, -3, 0, 3, 0, 0, 1),
    ],
    [
        (0, 2, 0, 4, 1, 4, 1, 9, 3, 9, 10, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1),
        (0, 0, 1, 0, 1, -1, 0, 0, -1, 1, 0, 0),
        (-3, 3, -8, 6, 0, -2, 6, -6, 0, 2, 0, -4),
    ],
    [
        (0, 2, 0, 5, 1, 5, 1, 8, 4, 8, 9, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1),
        (0, 0, 1, 0, 1, -1, 1, 0, 0, 1, 1, 0),
        (0, -1, -6, 4, 0, -3, 4, -4, -2, 3, 0, -3),
    ],
    [
        (0, 1, 0, 5, 1, 5, 1, 8, 4, 8, 11, 12),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 1, -1, 0, 0),
        (0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 1, 0),
        (0, -1, 0, -1, -1, -5, -1, 5, 0, 1, 2, 1),
    ],
]


def word(d):
    return "".join(str(x+1) for x in d)


def main():
    pool = {tuple(int(ch)-1 for ch in s) for s in REMAINING}
    check(len(pool) == 40)
    check(all(sum(d) == 0 and sum(i*x for i, x in enumerate(d)) % P == 0
              for d in pool))
    check(sum(len(orbit(d)) for d in pool) ==
          len(set().union(*(orbit(d) for d in pool))))
    direct = set()
    signed = set()
    counts = Counter()
    for w, *rows in EXAMPLES:
        d = end_data(w, rows[0], P)
        check(d in pool and hodge(d) == 4 and d not in direct, word(d))
        numbers, units = surface(w, rows, P)
        check(units == [0], "nonsplit cover")
        print("certificate", word(d), dict(numbers))
        counts.update(numbers)
        direct.add(d)
        signed.update(orbit(d) | orbit(negate(d)))
    print("total", dict(counts))
    base = basic_blocks()
    extra = set()
    for d in sorted(pool):
        if hodge(d) != 3:
            continue
        for b in sorted(base):
            if minus(d, b) in signed:
                print("product", word(d), b, minus(d, b))
                extra.add(d)
                break
    check(len(direct) == 26 and len(extra) == 6)
    for a in (3, 4):
        for name, subset in [("original", pool), ("resolved", direct | extra),
                             ("remaining", pool - direct - extra)]:
            selection = [d for d in subset if hodge(d) == a]
            print(name, a, len(selection), sum(dimension(d) for d in selection))
    for d in sorted(pool - direct - extra):
        print("remaining", hodge(d), word(d))


if __name__ == "__main__":
    main()
