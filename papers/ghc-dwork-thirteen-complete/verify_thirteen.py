"""Verify all 2657 nonzero character types in Dwork degree thirteen.

The complete calculation uses only integer arithmetic. Matrices are
recorded in the file. A walk index speeds up finding decompositions.
Every decomposition is checked again on the actual jump vectors.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, prod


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


def check_sum(c, omit, w, modulus, multipliers):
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
            for m in multipliers:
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


def surface(w, rows, modulus, order):
    d = len(w) // 2
    check(len(w) == 12 and len(rows) == d-2)
    check(all(len(row) == 2*d for row in rows))
    check(rank(rows) == len(rows))
    # In the squarefree denominators below, the order of the
    # restriction is the product of the primes detecting w.
    check(modulus in (13, 26))
    check(gcd_all(modulus, w) == 1)
    actual = 1
    for prime in ((2, 13) if modulus == 26 else (13,)):
        check(rank(rows, prime) == len(rows))
        if rank(rows + [w], prime) > len(rows):
            actual *= prime
    check(order == actual and order in (1, 2, 13))
    multipliers = [0] if order == 1 else list(range(1, order))
    c = list(zip(*(bary(row) for row in rows)))
    out = Counter()
    for k in range(d+1):
        for omit in combinations(range(d), k):
            n = check_sum(c, omit, bary(w), modulus, multipliers)
            if n:
                out["full" if not k else "partial"] += 1
                out["lifts"] += n
    return out


def gcd_all(n, w):
    # Squarefree n.
    return prod(p for p in (2, 13) if n % p == 0 and all(x % p == 0 for x in w))


def end_data(w, t, n, grid=True):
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
    if not grid:
        check(any(f.values()), "zero end difference")
        return f
    check(2*n % P == 0)
    e = 2*n // P
    check(all(not f[i] for i in range(2*n) if i % e))
    return tuple(f[i*e] for i in range(P))


# Each entry gives a character row, then a monomial matrix with four
# rows. Its first row prescribes the product map. All pairs are in
# ordinary X,Y coordinates. Linear character exponents are (a,b)
# for a zero exponent a/N and a nonzero interior exponent b/N.
SURFACES = [
    # 1-19. Denominator 13, nontrivial restriction.
    [  # 1
        (0, 1, 0, 5, 0, 12, 1, 3, 1, 8, 11, -3),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -1),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
    ],
    [  # 2
        (0, 1, 0, 2, 0, 11, 1, 5, 1, 8, 11, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 1, 1, -1, 0, 1, 1, 0, 1, 0, 1, -1),
        (0, 1, 2, -1, 1, 1, 1, 0, 1, 0, 2, -1),
        (0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0),
    ],
    [  # 3
        (0, 1, 0, 12, 1, 3, 1, 5, 1, 8, 11, -3),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
    ],
    [  # 4
        (0, 1, 0, 12, 1, 3, 1, 4, 1, 9, 11, -3),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1),
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0),
    ],
    [  # 5
        (0, 1, 0, 5, 1, 2, 1, 8, 1, 11, 8, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, -1, 1, 0, 1, 0, -1, 0, 0),
        (0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0),
        (0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 2, -1),
    ],
    [  # 6
        (0, 1, 0, 5, 1, 3, 1, 8, 2, 10, 8, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 1, 0, 0, 0, -1, 1, 0, 0, 0),
        (0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 2, -1),
        (0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0),
    ],
    [  # 7
        (0, 1, 0, 12, 1, 4, 1, 9, 2, 2, 9, -2),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 1, 2, -1, 1, 1, 0, 1, 1, 0, 1, 0),
        (0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1),
    ],
    [  # 8
        (0, 1, 0, 6, 1, 4, 1, 7, 2, 9, 4, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
    ],
    [  # 9
        (0, 1, 0, 3, 1, 5, 1, 10, 2, 8, 9, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, 0, 0, -1, 0, 0, 0, 1, 0, 0),
        (0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 2, -1),
        (0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0),
    ],
    [  # 10
        (0, 2, 0, 3, 1, 11, 2, 4, 2, 9, 10, -3),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 1, 2, 0, 1, 1, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, -1),
        (0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1),
    ],
    [  # 11
        (0, 1, 0, 3, 1, 4, 1, 9, 2, 10, 8, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 1, 1, 0, 1, 0, 1, 0, 2, 0, 2, -1),
        (0, 0, 1, -1, -1, 1, 0, -1, -1, 1, 0, 0),
        (0, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 0),
    ],
    [  # 12
        (0, 1, 0, 12, 1, 2, 1, 6, 2, 7, 6, -2),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, -1, 1, -1, 1, -1),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0),
        (0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0),
    ],
    [  # 13
        (0, 1, 0, 5, 1, 6, 1, 7, 3, 8, 10, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 1, -1, 1, 0, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
    ],
    [  # 14
        (0, 1, 0, 6, 1, 6, 1, 7, 3, 7, 5, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
    ],
    [  # 15
        (0, 1, 0, 6, 1, 6, 1, 7, 4, 7, 10, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 1, 1, -1, 0, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
    ],
    [  # 16
        (0, 1, 0, 4, 1, 6, 1, 7, 10, -4, 12, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
    ],
    [  # 17
        (0, 1, 0, 6, 1, 7, 1, 8, 4, -1, 5, 5),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 1, 0, -1, 0, -1, 0, 0, 1, -1),
        (0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1),
    ],
    [  # 18
        (0, 1, 0, 12, 1, 2, 1, 8, 5, 5, 8, -2),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -1),
        (0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
    ],
    [  # 19
        (0, 1, 0, 3, 1, 5, 1, 8, 8, -3, 12, -1),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 1, 1, 0, 1, 0, 1, 0, 1, -1, 2, -1),
        (0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
    ],
    # 20-45. Denominator 13, split restriction.
    [  # 20
        (1, 7, 3, 10, 5, 2, 11, 11, 0, 0, 1, 4),
        (-1, -1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 1),
        (0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, -1),
        (0, 2, 2, 0, -1, 0, -1, 0, -1, -1, -1, -1),
        (2, 2, 0, 0, -2, 1, -1, -1, 0, 0, -2, 0),
    ],
    [  # 21
        (1, 6, 5, 8, 0, 10, 1, 3, 0, 6, 2, 11),
        (-1, -1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 1),
        (0, 1, 1, -1, 0, 0, -2, 1, 0, -1, 0, 0),
        (0, 2, 1, 1, -3, 1, -1, 0, -1, -1, -1, -1),
        (-1, 1, -1, 1, -3, 0, 1, -2, 0, 0, 1, -1),
    ],
    [  # 22
        (3, 8, 5, 6, 0, 3, 1, 10, 0, 2, 6, 9),
        (-1, -1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 1),
        (0, 0, 0, 0, 2, -1, 0, 1, 0, 0, 0, 0),
        (0, 2, 2, 0, -1, 0, -1, 0, -2, 0, -1, -1),
        (-2, 2, 0, 0, -1, 0, 0, 0, -1, 1, -1, 1),
    ],
    [  # 23
        (2, 7, 5, 8, 6, 11, 0, 0, 0, 9, 1, 3),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
        (0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 1, -1),
        (1, -3, 0, 0, 3, -1, 0, 0, -4, 2, -2, 4),
    ],
    [  # 24
        (1, 6, 4, 7, 5, 10, 0, 2, 0, 11, 1, 5),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
        (0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 1, -1),
        (-3, -5, 0, -7, -2, -4, 0, 0, 1, 5, 9, -1),
    ],
    [  # 25
        (3, 10, 4, 9, 1, 6, 5, 7, 0, 0, 2, 11),
        (-1, -1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 1),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
        (0, 2, 1, 1, -2, 0, -2, 0, -1, -1, -1, -1),
        (-4, 0, 0, 0, -1, 3, 1, -3, 2, 2, 3, 1),
    ],
    [  # 26
        (1, 11, 5, 7, 6, 8, 0, 1, 0, 1, 3, 9),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0),
        (0, 2, 1, 1, 1, 1, 0, -2, -1, -1, -2, 0),
        (0, -2, -2, 0, -1, 1, 1, 1, 7, 0, 3, -3),
    ],
    [  # 27
        (1, 11, 2, 6, 4, 8, 0, 1, 0, 1, 8, 10),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0),
        (0, 2, 1, 1, 1, 1, -2, 0, -1, -1, -2, 0),
        (0, -2, 1, -1, 0, -2, 3, -1, -2, 0, -1, 1),
    ],
    [  # 28
        (0, 5, 0, 6, 1, 7, 4, 12, 10, 1, 12, 8),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, -1, 1, 0, 0, -1, 0, 0, 0),
        (0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 2, -1),
        (1, 1, 4, -3, -4, 3, -3, 1, 0, -1, 1, -1),
    ],
    [  # 29
        (1, 4, 2, 10, 6, 9, 0, 1, 0, 8, 1, 10),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 2, 0, 2, 1, 0, -1, -1, -2, 0, 0, -1),
        (0, 2, 0, 0, 0, 2, -2, 0, -1, -1, -1, -1),
        (0, 2, -2, 0, -1, 0, -1, 0, -2, 0, 1, 0),
    ],
    [  # 30
        (0, 6, 1, 4, 2, 7, 3, 9, 7, 3, 11, 10),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, 0),
        (0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0),
        (-2, -1, -1, 0, 0, 1, 1, 0, -2, 3, 0, -3),
    ],
    [  # 31
        (0, 11, 1, 8, 2, 5, 3, 2, 8, 11, 10, 2),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, 0, 0, 0, 1, -1, -1, 1, 0, 0),
        (0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, -1),
        (4, -1, 6, -3, 0, 3, 2, 0, 0, 0, 0, 1),
    ],
    [  # 32
        (0, 5, 0, 6, 1, 7, 4, 12, 9, 1, 12, 8),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, -1, 1, 0, 0, 1, 0, 0, 0),
        (0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 2, -1),
        (2, -1, -4, 4, 2, -4, -2, 1, 0, -1, -2, 1),
    ],
    [  # 33
        (0, 2, 0, 6, 1, 9, 4, 4, 5, 7, 11, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, 0, 0, -1, 0, -1, 1, 0, 0),
        (0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, -1),
        (0, -1, 2, 0, 4, -3, -4, 3, 0, 0, 0, 1),
    ],
    [  # 34
        (0, 2, 0, 11, 1, 3, 3, 3, 10, 10, 12, 10),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1),
        (0, 0, 1, 0, 1, 1, 1, 0, 1, -1, 1, 0),
        (-3, -1, 0, 1, -2, 0, -3, 0, 0, 0, -1, 0),
    ],
    [  # 35
        (0, 2, 0, 6, 0, 7, 1, 10, 2, 3, 10, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0),
        (0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 2, -1),
        (-4, -1, -1, 0, 0, 0, 4, -3, -5, 3, 0, 1),
    ],
    [  # 36
        (0, 1, 0, 4, 0, 9, 1, 2, 1, 11, 8, 12),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0),
        (0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 0),
        (0, 4, 0, 3, 0, 0, 4, -5, 4, 5, 6, -4),
    ],
    [  # 37
        (0, 2, 0, 5, 0, 6, 1, 7, 2, 8, 4, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0),
        (0, 0, 1, -1, 0, 0, 0, 0, -1, 1, -1, 0),
        (-3, 6, -1, 0, 0, 2, 0, -2, 1, 0, 7, -6),
    ],
    [  # 38
        (1, 5, 4, 11, 6, 6, 0, 1, 0, 7, 0, 11),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
        (-1, 0, 3, -5, -3, -3, -2, 0, -2, 3, -2, 0),
    ],
    [  # 39
        (0, 2, 0, 11, 1, 4, 1, 6, 2, 7, 10, 9),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0),
        (0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1),
        (-2, 4, 6, -4, 0, 0, 0, -1, 2, 1, 0, -3),
    ],
    [  # 40
        (0, 2, 0, 5, 1, 3, 1, 8, 2, 10, 10, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0),
        (0, 2, 0, 0, -4, 3, 1, 0, 2, -3, 2, -2),
    ],
    [  # 41
        (0, 3, 0, 5, 1, 8, 1, 10, 4, 2, 9, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0),
        (0, 1, 1, 0, 1, 0, 1, -1, 1, 0, 1, 0),
        (0, -2, -4, 0, -8, 0, 0, 2, -3, -2, -8, 2),
    ],
    [  # 42
        (1, 1, 4, 10, 5, 6, 0, 11, 0, 12, 1, 1),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
        (0, 0, 1, 0, 0, 0, 0, 0, -1, 0, -1, 1),
        (0, 0, -2, -1, 1, -2, -3, 0, 3, 0, 0, 1),
    ],
    [  # 43
        (0, 2, 0, 4, 1, 4, 1, 9, 3, 9, 10, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1),
        (0, 0, 1, 0, 1, -1, 0, 0, -1, 1, 0, 0),
        (-3, 3, -8, 6, 0, -2, 6, -6, 0, 2, 0, -4),
    ],
    [  # 44
        (0, 2, 0, 5, 1, 5, 1, 8, 4, 8, 9, 11),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1),
        (0, 0, 1, 0, 1, -1, 1, 0, 0, 1, 1, 0),
        (0, -1, -6, 4, 0, -3, 4, -4, -2, 3, 0, -3),
    ],
    [  # 45
        (0, 1, 0, 5, 1, 5, 1, 8, 4, 8, 11, 12),
        (1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0),
        (0, 0, 0, 1, 0, 0, 0, 0, 1, -1, 0, 0),
        (0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 1, 0),
        (0, -1, 0, -1, -1, -5, -1, 5, 0, 1, 2, 1),
    ],
    # 46-50. Denominator 26, restriction of order two.
    [  # 46
        (2, 20, 8, 16, 0, 2, 0, 2, 1, 3, 12, 20),
        (-1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1),
        (0, -1, -1, -1, 1, 1, 2, 0, 1, 0, 0, 0),
        (0, -1, 1, 0, -2, 1, 0, 0, 0, 1, 2, 0),
        (0, 0, -1, -1, 1, 1, 1, -1, 0, 0, -1, 1),
    ],
    [  # 47
        (2, 18, 8, 14, 12, 20, 0, 3, 0, 23, 2, 2),
        (-1, -1, -1, -1, -1, -1, 1, 0, 1, 0, 1, 1),
        (0, -2, 0, 0, -2, 0, 1, 0, 1, 0, 0, 0),
        (0, -4, -2, 2, -2, 0, 3, -1, 0, 1, 0, 0),
        (0, 2, 0, -2, 2, -2, -1, 0, 0, 0, 1, 1),
    ],
    [  # 48
        (2, 9, 6, 12, 0, 8, 0, 18, 2, 22, 16, 25),
        (-1, -1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 1),
        (0, 0, -1, 1, -1, 0, -2, 2, -1, 1, 0, 0),
        (0, -1, -2, 0, 0, -1, -3, 2, 0, 0, 1, 0),
        (0, -1, -1, -1, 0, 0, 0, -1, 2, 0, 0, 1),
    ],
    [  # 49
        (2, 14, 6, 12, 9, 20, 0, 10, 0, 16, 2, 21),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, -4, 2, -2, 0, 0, 3, 1, -1, 1, 0, 0),
        (0, -2, 2, 0, 1, -2, 1, 1, 0, 0, 1, 0),
        (0, 4, -4, 2, -1, 0, -3, -1, 2, 0, 0, 1),
    ],
    [  # 50
        (2, 16, 6, 10, 14, 21, 0, 8, 0, 17, 2, 6),
        (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        (0, 0, 0, -2, -2, -1, 2, 2, 1, 2, 0, 0),
        (0, -1, -1, 1, 0, 0, 1, -1, 0, 0, 1, 0),
        (0, -1, 1, 1, 2, 1, -4, -2, 0, -3, 0, 1),
    ],
    # 51. Denominator 13, split, followed by two extra maps.
    [  # 51
        (1, 8, 3, 9, 4, 11, 0, 8, 1, 5, 0, 1),
        (-1, -1, -1, -1, -1, -1, 1, 0, 1, 0, 1, 1),
        (0, 2, -1, 1, -1, 1, -4, 1, 4, -2, 0, 0),
        (0, 0, -1, 0, 0, 0, 0, 0, 1, -1, 1, 0),
        (0, 2, -1, 0, -1, 1, -3, 0, 4, -2, 0, 1),
    ],
]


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


def representatives():
    # Translate a letter of largest multiplicity to zero.
    for rest in combinations_with_replacement(range(P), P - 2):
        if sum(rest) % P:
            continue
        counts = Counter((0, 0) + rest)
        if max(counts.values()) != counts[0]:
            continue
        d = tuple(counts[i] - 1 for i in range(P))
        if d == max(orbit(d)):
            yield d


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


def walk(d):
    result = []
    for u in range(1, 7):
        values = []
        total = 0
        for j in range(P):
            total += d[u * j % P]
            values.append(total)
        check(total == 0 and sum(values) % P == 0)
        mean = sum(values) // P
        result.extend(x - mean for x in values)
    return tuple(result)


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


def make_search(blocks):
    rows = sorted(blocks)
    vectors = [walk(z) for z in rows]
    lookup = dict(zip(vectors, rows))
    masks = [{-1: 0, 0: 0, 1: 0} for _ in vectors[0]]
    for index, v in enumerate(vectors):
        check(max(map(abs, v)) == 1)
        for x, table in zip(v, masks):
            table[x] |= 1 << index

    @lru_cache(None)
    def solve(v, count):
        if count == 1:
            return (lookup[v],) if v in lookup else None
        possible = (1 << len(rows)) - 1
        for x, table in zip(v, masks):
            if abs(x) > count:
                return None
            if abs(x) == count:
                possible &= table[1 if x > 0 else -1]
            elif abs(x) == count - 1:
                possible &= ~table[-1 if x > 0 else 1]
            if not possible:
                return None
        while possible:
            i = (possible & -possible).bit_length() - 1
            possible &= possible - 1
            tail = solve(minus(v, vectors[i]), count - 1)
            if tail:
                return (rows[i],) + tail
        return None

    return solve


def word(d):
    return "".join("0123456789ABCDE"[x+1] for x in d)


def surfaces():
    check(len(SURFACES) == 51)
    by_class = [set() for _ in range(4)]
    counts = [Counter() for _ in range(4)]
    for i, (w, *rows) in enumerate(SURFACES, 1):
        group = int(i > 19) + int(i > 45) + int(i > 50)
        n = (13, 13, 26, 13)[group]
        order = (13, 1, 2, 1)[group]
        summary = surface(w, rows, n, order)
        counts[group].update(summary)
        t = rows[0]
        if i == 51:
            # The six-curve difference is on the doubled grid.
            actual = end_data(w, t, n, grid=False)
            expected = Counter((0, 0, 2, 2, 11, 17))
            expected.subtract((8, 10, 12, 16, 18, 20))
            check(all(actual[j] == expected[j] for j in range(26)))
            w += (1, 3, 0, 11)
            t += (1, 1, 1, 1)
        d = end_data(w, t, n)
        check(any(d) and min(d) >= -1 and sum(d) == 0)
        check(sum(j*x for j, x in enumerate(d)) % P == 0)
        check(hodge(d) == (3 if i == 51 else 4))
        print("surface", i, word(d), dict(summary))
        by_class[group].update(orbit(d) | orbit(negate(d)))
    for g in range(4):
        print("family", g+1, len(by_class[g]), dict(counts[g]))
    return by_class


def main():
    basic = basic_blocks()
    solve = make_search(basic)
    extra = surfaces()
    ranks, types, counts = Counter(), Counter(), Counter()
    direct = [0] * 4
    for d in representatives():
        c = hodge(d)
        value = 6 - c
        check(max(map(abs, walk(d))) == value)
        kind = 0
        surface_part = None
        cert = solve(walk(d), value)
        if cert is None:
            for j, allowed in enumerate(extra, 1):
                cost = 3 if j == 4 else 2
                if value == cost and d in allowed:
                    kind, surface_part, cert = j, d, ()
                    direct[j-1] += 1
                    break
                if value == cost + 1:
                    for b in sorted(basic):
                        if minus(d, b) in allowed:
                            kind, surface_part, cert = j, minus(d, b), (b,)
                            break
                    if kind:
                        break
        # Check every decomposition on jump vectors, independently
        # of the walk index used to retrieve the certificate.
        check(cert is not None and all(b in basic for b in cert), word(d))
        rest = d
        if kind:
            check(surface_part in extra[kind-1])
            rest = minus(rest, surface_part)
        for b in cert:
            rest = minus(rest, b)
        check(not any(rest), d, surface_part, cert)
        check(len(cert) + (0, 2, 2, 2, 3)[kind] == value)
        if kind >= 3:
            print("last eight", word(d), kind, surface_part, cert)
        counts[c, kind] += 1
        dim = dimension(d)
        for j in range(c+1):
            ranks[j] += dim
            types[j] += 1
    check(P * ranks[0] == (P-1)**P - (P-1))
    check(sum(counts.values()) == 2657)
    print("direct", direct)
    print("step, basic only, families 1 to 4, cumulative types, rank")
    for c in range(6):
        print(c, *(counts[c, k] for k in range(5)), types[c], ranks[c])


if __name__ == "__main__":
    main()
