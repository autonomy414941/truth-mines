"""Finite verifications for the cubic-triples note, with exact residues only.

This checks index data and degree placement, independent of the geometric
claims about supports. Run with the Python standard library.
"""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd


def require(condition, *where):
    if not condition:
        raise ArithmeticError(where)


T = (1, 7, 13)
UNITS = T + tuple(18 - g for g in T)


def act(a, g):
    return tuple(sorted(g * x % 18 for x in a))


def total(a, g):
    n = sum(act(a, g))
    require(n % 18 == 0, a, g)
    return n // 18


def orbit(a):
    return min(act(a, g) for g in T)


def sig(a):
    return tuple(total(a, g) for g in T)


A0 = {(1, 2, 7, 8), (1, 3, 5, 9), (2, 3, 4, 9)}
A1 = {
    (1, 1, 2, 14), (1, 1, 6, 10), (1, 2, 2, 13),
    (1, 3, 4, 10), (1, 3, 16, 16), (1, 5, 6, 6),
    (2, 2, 3, 11), (2, 2, 6, 8), (2, 3, 5, 8),
    (2, 4, 6, 6), (3, 4, 5, 6),
}
A2 = {(1, 1, 7, 9), (1, 2, 3, 12), (1, 2, 6, 9), (1, 4, 6, 7)}


def profiles():
    found = Counter()
    for a in combinations_with_replacement(range(1, 18), 4):
        if sum(a) % 18 == 0 and sorted(sig(a)) == [1, 2, 2]:
            require(gcd(18, *a) in (1, 2), a)
            found[orbit(a)] += 1
    require(set(found) == A0 | A1 | A2, found)
    require(len(found) == 18 and set(found.values()) == {3}, found)
    return len(found)


LINEAR = (
    ((1, 1, 2, 14), (4, 8, 8, 16), ((2, 16), (14, 4)), (2, 1, 3)),
    ((1, 2, 2, 13), (5, 7, 7, 17), ((1, 17), (13, 5)), (2, 3, 1)),
    ((1, 2, 7, 8), (1, 8, 11, 16), ((2, 16), (7, 11)), (2, 1, 3)),
    ((1, 3, 5, 9), (3, 3, 13, 17), ((1, 17), (5, 13)), (2, 1, 1)),
    ((1, 5, 6, 6), (3, 3, 13, 17), ((1, 17), (5, 13)), (2, 1, 1)),
    ((2, 3, 4, 9), (3, 3, 14, 16), ((2, 16), (4, 14)), (2, 1, 1)),
    ((2, 4, 6, 6), (3, 3, 14, 16), ((2, 16), (4, 14)), (2, 1, 1)),
    ((3, 4, 5, 6), (3, 3, 13, 17), ((4, 17), (5, 13)), (2, 1, 1)),
)
QUADRATIC = (
    ((7, 7, 16, 6), (11, 1, 3, 3), 1),
    ((7, 10, 16, 3), (11, 1, 3, 3), 2),
    ((16, 1, 16, 3), (2, 10, 3, 3), 2),
    ((8, 8, 17, 3), (10, 2, 3, 3), 3),
    ((8, 8, 14, 6), (10, 2, 3, 3), 1),
    ((17, 2, 14, 3), (1, 11, 3, 3), 2),
)


def match(lists, pairs):
    rest = [list(t) for t in lists]
    merged = []
    for i, x, j, y in pairs:
        require(i < j and x in rest[i] and y in rest[j], lists, pairs)
        rest[i].remove(x)
        rest[j].remove(y)
        if (x + y) % 18:
            merged.append((x + y) % 18)
    return sorted(merged + sum(rest, []))


def pairs():
    seen = set()
    for a, b, links, expected in LINEAR:
        require(sig(a) == (1, 2, 2) and sig(b) == expected, a, b)
        rest = match((a, b), [(0, x, 1, y) for x, y in links])
        require(len(rest) == (5 if (4, 17) in links else 4), rest)
        for g in UNITS:
            x, y = total(a, g), total(b, g)
            require(sorted((x, y)) in ([1, 2], [2, 3]), a, b, g)
            require(total(rest, g) == (1 if x + y == 3 else len(rest) - 1),
                    a, b, g, rest)
            for u, v in links:
                if g in T:
                    expected_sum = 21 if (u, v) == (4, 17) else 18
                    require(u * g % 18 + v * g % 18 == expected_sum, a, b, g)
        seen.add(orbit(a))
    for a, b, pattern in QUADRATIC:
        require(sorted(sig(a)) == [1, 2, 2], a)
        require(all(x + y == 3 for x, y in zip(sig(a), sig(b))), a, b)
        merged = [a[0] + b[0], a[1] + b[0], a[2] + 2 * b[1]]
        rest = sorted(x % 18 for x in merged + [a[3], b[2], b[2], b[3], b[3]]
                      if x % 18)
        require(rest == ([3] * 4 + [6] if pattern == 1 else [3] * 6), a, rest)
        require(sig(rest) == (1, 1, 1), a, rest)
        seen.add(orbit(a))
    for a, b, *_ in LINEAR + QUADRATIC:
        require(9 not in b and gcd(18, *b) in (1, 2), a, b)
        require(sig(b).count(2) == 1, a, b)
    require(seen == A0 | A1, seen)
    return len(seen)


TRIPLES = (
    ((1, 2, 7, 8), (2, 7, 13, 14), (4, 5, 10, 17), -1,
     ((1, 13, 2, 5), (1, 14, 2, 4), (0, 1, 2, 17), (0, 8, 2, 10))),
    ((1, 3, 5, 9), (3, 7, 9, 17), (3, 9, 11, 13), 1,
     ((0, 1, 1, 17), (0, 9, 1, 9), (1, 7, 2, 11), (0, 5, 2, 13))),
    ((2, 3, 4, 9), (3, 9, 10, 14), (3, 8, 9, 16), 1,
     ((0, 4, 1, 14), (0, 9, 1, 9), (1, 10, 2, 8), (0, 2, 2, 16))),
)


def triples():
    require({r[0] for r in TRIPLES} == A0)
    for x, y, z, epsilon, links in TRIPLES:
        require(y == act(x, 7) and z == act(x, epsilon * 13), x, y, z)
        edges = Counter((i, j) for i, _, j, _ in links)
        require(sorted(edges.values()) in ([1, 1, 2], [2, 2]), x, edges)
        rest = match((x, y, z), links)
        require(len(rest) == 4, x, rest)
        for g in UNITS:
            orders = sorted(total(c, g) for c in (x, y, z))
            require(orders in ([1, 2, 2], [2, 2, 3]), x, g)
            require(total(rest, g) == sum(orders) - 4, x, g)
    return len(TRIPLES)


LOWER = {
    (1, 2, 7, 8): ((1, 2, 7, 8), (1, 1, 2, 2), (1, 1, 2, 2), ()),
    (1, 3, 5, 9): ((1, 3, 5), (1, 3, 3, 5), (), (1, 1, 1, 1)),
    (2, 3, 4, 9): ((2, 3, 4), (2, 3, 3, 4), (), ()),
}


def lower():
    require(set(LOWER) == A0)
    opposite = 0
    for a, row in LOWER.items():
        rank = 12
        for q, v in zip((9, 6, 3, 2), row):
            t = tuple(sorted(x % q for x in a if x % q))
            require(v == (t if len(t) > 2 else ()), a, q, v, t)
            if v:
                rank += (len(t) - 2) * sum(gcd(i, q) == 1 for i in range(q))
            if len(v) == 4 and q > 2 and sum(v) == 2 * q:
                require(tuple(sorted(q - i for i in v)) == v, v)
                opposite += 1
        require(rank == 2 - 36 + sum(18 - gcd(i, 18) for i in a), a, rank)
    require(opposite == 4, opposite)
    return opposite


def placements():
    n = kpos = 0
    for counts in product(range(9), repeat=6):
        a, w = counts[:3], counts[3:]
        A = sum(a)
        ds = [A - u + v for u, v in zip(a, w)]
        d = max(ds)
        if any((d - u) % 2 for u in ds):
            continue
        k = max(A - d, 0)
        n += 1
        kpos += int(k > 0)
        require(k <= min(a) and A - 3 * k <= d - 2 * k, counts)
        for u, v in zip(a, w):
            free = (d - 2 * k) - ((A - 3 * k) - (u - k))
            require(free >= v and (free - v) % 2 == 0, counts)
        if d <= 1:
            require(k == 0 and A <= 1, counts)
    return n, kpos


if __name__ == "__main__":
    print("signature orbits:", profiles())
    print("pair constructions:", pairs())
    print("triple constructions:", triples())
    print("opposite lower components:", lower())
    print("valid degree tests, including positive deficits:", placements())
