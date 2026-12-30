"""Exact toric surface test for the lists used in degree thirteen."""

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


def partial_sums(v, rows, p):
    d = len(v) // 2
    check(len(v) == 2 * d and len(rows) == d - 2)
    check(all(len(row) == 2 * d for row in rows))
    check(rank(rows + [v], p) == d - 1)
    for k in range(1, d + 1):
        for omit in combinations(range(d), k):
            block = [[row[2 * i + j] for i in omit for j in (0, 1)]
                     for row in rows + [v]]
            r = rank(block[:-1])
            check(r >= k - 2, "dominance", omit)
            if r == k:
                check(rank(block, p) == k + 1, "proper subsum", omit)


def barycentric(v):
    return [z for a, b in zip(v[::2], v[1::2]) for z in (a, b - a, -b)]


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


def full_sum(v, rows, p):
    w = barycentric(v)
    c = list(zip(*(barycentric(row) for row in rows)))
    tested = 0
    for choice in combinations(range(len(c)), len(rows)):
        matrix = [c[i] for i in choice]
        determinant = det(matrix)
        if not determinant:
            continue
        a = abs(determinant)
        sign = 1 if determinant > 0 else -1
        columns = list(zip(*adjugate(matrix)))
        u = [[sign * dot(row, col) for col in columns] for row in c]
        chosen = [w[i] for i in choice]
        f = [a * i - dot(t, chosen) for i, t in zip(w, u)]
        first = [next((x for x in t if x), 0) for t in u]
        den = a * p
        for h in subgroup(u, a):
            for m in range(1, p):
                tested += 1
                for s in range(0, len(c), 3):
                    total = 0
                    for i in range(s, s + 3):
                        t = (m * f[i] + p * h[i]) % den
                        if not t:
                            if first[i] < 0:
                                t = den
                            elif first[i] == 0:
                                # Identically integral, hence cannot be strict.
                                t = 2 * den
                        total += t
                    if total != den:
                        break
                else:
                    raise ArithmeticError("interior witness", choice, m, h)
    check(tested > 0)
    return tested


SURFACES = [
    ((0, 1, 0, 5, 0, 12, 1, 4, 1, 9, 11, 8),
     (0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1),
     (0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -1),
     (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
    ((0, 1, 0, 2, 0, 11, 1, 6, 1, 9, 11, 10),
     (0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0),
     (0, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1),
     (0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0)),
    ((0, 1, 0, 12, 1, 4, 1, 6, 1, 9, 11, 8),
     (0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1),
     (0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1),
     (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0)),
    ((0, 1, 0, 12, 1, 4, 1, 5, 1, 10, 11, 8),
     (0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1),
     (0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1),
     (0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0)),
    ((0, 1, 0, 5, 1, 3, 1, 9, 1, 12, 8, 7),
     (0, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 0),
     (0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0),
     (0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1)),
    ((0, 1, 0, 5, 1, 4, 1, 9, 2, 12, 8, 7),
     (0, 0, 0, 1, 0, 0, 0, -1, 1, 1, 0, 0),
     (0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1),
     (0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0)),
    ((0, 1, 0, 12, 1, 5, 1, 10, 2, 4, 9, 7),
     (0, 1, 2, 1, 1, 2, 0, 1, 1, 1, 1, 1),
     (0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1),
     (0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0)),
    ((0, 1, 0, 6, 1, 5, 1, 8, 2, 11, 4, 3),
     (0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1),
     (0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 0),
     (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
    ((0, 1, 0, 3, 1, 6, 1, 11, 2, 10, 9, 8),
     (0, 0, 1, 1, 0, -1, 0, 0, 0, 1, 0, 0),
     (0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1),
     (0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0)),
    ((0, 2, 0, 3, 1, 12, 2, 6, 2, 11, 10, 7),
     (0, 1, 2, 2, 1, 2, 1, 1, 1, 1, 1, 1),
     (0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0),
     (0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1)),
    ((0, 1, 0, 3, 1, 5, 1, 10, 2, 12, 8, 7),
     (0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1),
     (0, 0, 1, 0, -1, 0, 0, -1, -1, 0, 0, 0),
     (0, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 0)),
    ((0, 1, 0, 12, 1, 3, 1, 7, 2, 9, 6, 4),
     (0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 1, 0),
     (0, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1),
     (0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0)),
    ((0, 1, 0, 5, 1, 7, 1, 8, 3, 11, 10, 9),
     (0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1),
     (0, 0, 0, 0, 0, 1, 0, 1, -1, 0, 0, 0),
     (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
    ((0, 1, 0, 6, 1, 7, 1, 8, 3, 10, 5, 4),
     (0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1),
     (0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, 0),
     (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
    ((0, 1, 0, 6, 1, 7, 1, 8, 4, 11, 10, 9),
     (0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1),
     (0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0),
     (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
    ((0, 1, 0, 4, 1, 7, 1, 8, 10, 6, 12, 11),
     (0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0),
     (0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1),
     (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
    ((0, 1, 0, 6, 1, 8, 1, 9, 4, 3, 5, 10),
     (0, 0, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0),
     (0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1),
     (0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1)),
    ((0, 1, 0, 12, 1, 3, 1, 9, 5, 10, 8, 6),
     (0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1),
     (0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1),
     (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
    ((0, 1, 0, 3, 1, 6, 1, 9, 8, 5, 12, 11),
     (0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1),
     (0, 0, 0, 0, 0, 0, 1, 1, -1, 0, 0, 0),
     (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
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


def surface_blocks():
    answer = set()
    tested = 0
    for v, *directions in SURFACES:
        check(len(v) == 12 and all(0 <= i < P for i in v))
        a, b = v[::2], v[1::2]
        diff = sorted((y - x) % P for x, y in zip(a, b))
        check(diff[0] > 0 and diff == [P - i for i in reversed(diff)])
        d = jumps(a, b)
        check(any(d))
        rows = [(1,) * len(v)] + directions
        partial_sums(v, rows, P)
        tested += full_sum(v, rows, P)
        answer |= orbit(d) | orbit(negate(d))
    print("lists, vertex tests and signed affine blocks",
          len(SURFACES), tested, len(answer))
    return answer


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


def run():
    basic = basic_blocks()
    extra = surface_blocks()
    solve = make_search(basic)
    counts, ranks, deficits = Counter(), Counter(), Counter()
    unresolved = []
    for d in representatives():
        c = hodge(d)
        value = 6 - c
        check(max(map(abs, walk(d))) == value)
        cert = solve(walk(d), value)
        surface = None
        if cert:
            kind = 0
        elif value == 2 and d in extra:
            kind, surface, cert = 1, d, ()
        elif value == 3 and any(minus(d, b) in extra for b in basic):
            b = next(b for b in sorted(basic) if minus(d, b) in extra)
            kind, surface, cert = 1, minus(d, b), (b,)
        else:
            kind = 2
            unresolved.append(d)
            cert = solve(walk(d), value + 1)
        # Check the certificate using the actual jumps, independently of walk().
        check(cert is not None and all(z in basic for z in cert), d)
        rest = d
        if surface is not None:
            check(surface in extra)
            rest = minus(d, surface)
        for z in cert:
            rest = minus(rest, z)
        check(not any(rest), d, surface, cert)
        cost = len(cert) + 2 * int(surface is not None)
        check(cost == value + int(kind == 2), d)
        dim = dimension(d)
        counts[c, kind] += 1
        for j in range(c + 1):
            ranks[j] += dim
            if j > 6 - cost:
                deficits[j] += dim
    check(P * ranks[0] == (P - 1) ** P - (P - 1))
    print("representatives", sum(counts.values()))
    print("step, basic, surface, remaining, Hodge rank, supported, difference")
    for c in range(6):
        print(c, *(counts[c, t] for t in range(3)),
              ranks[c], ranks[c] - deficits[c], deficits[c])
    print("remaining representatives by increasing letter")
    for d in unresolved:
        print(hodge(d), "".join("0123456789ABCDE"[x + 1] for x in d))


if __name__ == "__main__":
    run()
