"""Support certificates using alternating lists and threefold correspondences.

All checks are exact and use only the standard library. The hull check
uses all supporting planes through affinely independent triples.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, gcd, prod


def check(test, *extra):
    if not test:
        raise ArithmeticError(extra)


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    i, j, k = a
    x, y, z = b
    return j * z - k * y, k * x - i * z, i * y - j * x


def hull(a, theta, columns):
    # All binomial choices, even if a term cancels.
    parts = {1: [(0, 0, 0)], -1: [(0, 0, 0)]}
    for exponent, t, v in zip(a, theta, columns):
        check(t in (-1, 1))
        parts[1] = [plus(x, tuple(exponent * u for u in v)) for x in parts[1]]
        parts[t] += [plus(x, v) for x in parts[t]]
    return sorted(set(parts[1] + parts[-1]))


def interior(points):
    planes = set()
    for a, b, c in combinations(points, 3):
        normal = cross(minus(b, a), minus(c, a))
        divisor = gcd(*normal)
        if not divisor:
            continue
        for sign in (-1, 1):
            v = tuple(sign * x // divisor for x in normal)
            bound = dot(v, a)
            if all(dot(v, x) <= bound for x in points):
                planes.add((v, bound))
    check(any(dot(cross(minus(b, a), minus(c, a)), minus(d, a))
              for a, b, c, d in combinations(points, 4)))
    box = product(*(range(min(row) + 1, max(row)) for row in zip(*points)))
    return {x for x in box if all(dot(v, x) < c for v, c in planes)}


A = (0, 2, -4, -3)
TA = (-1, -1, 1, 1)
B = (3, -3, 0, 0)
TB = (1, -1, 1, -1)


def geometry():
    a = hull(A, TA, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1)])
    b = hull((0, 0, 0, 0), TB, [(3, 1, 0), (0, 1, 0), (0, 0, 1), (-3, -2, -1)])
    check(not interior(a))
    check(interior(b) == {(0, 0, 0)})
    print("A interior", sorted(interior(a)), "B interior", sorted(interior(b)))


@lru_cache(None)
def units(n):
    return tuple(u for u in range(1, n) if gcd(u, n) == 1)


def action(d, u, i=0):
    n = len(d)
    return tuple(d[(j * u + i) % n] for j in range(n))


def orbit(d):
    n = len(d)
    return {action(d, u, i) for u in units(n) for i in range(n)}


def representatives(n):
    for rest in combinations_with_replacement(range(n), n - 2):
        if sum(rest) % n:
            continue
        counts = Counter((0, 0) + rest)
        if max(counts.values()) != counts[0]:
            continue
        d = tuple(counts[i] - 1 for i in range(n))
        if max(orbit(d)) == d:
            yield d


def dimension(d):
    n = len(d)
    weight = factorial(n) * len(orbit(d))
    divisor = n * prod(factorial(x + 1) for x in d)
    check(weight % divisor == 0)
    return (weight // divisor) * d.count(-1)


def hodge(d):
    n = len(d)
    values = []
    for u in units(n):
        for j, x in enumerate(d):
            if x == -1:
                k = sum(((i - j) * u % n) * (a + 1) for i, a in enumerate(d))
                check(k % n == 0)
                values.append(k // n - 1)
    return min(values)


def letters(a, t, n):
    check(len(a) == len(t) == 4 and sorted(t) == [-1, -1, 1, 1])
    d = [0] * n
    for x, y in zip(a, t):
        d[x % n] += 1
        d[(x + y) % n] -= 1
    return tuple(d)


def geometric_blocks(n):
    d = letters(A, TA, n)
    out = orbit(d) | orbit(tuple(-x for x in d))
    if n == 9:
        out |= orbit(letters(B, TB, n))
    return out


def alternating(d):
    if max(map(abs, d)) != 1 or sum(d):
        return False
    for u in units(len(d)):
        a = [x for x in action(d, u) if x]
        if any(x == y for x, y in zip(a, a[1:] + a[:1])):
            return False
    return True


def theta(d):
    return -sum(i * x for i, x in enumerate(d)) % len(d)


def reflection_pairs(n):
    lists = defaultdict(list)
    for size in range(2, n + 1, 2):
        for choices in combinations(range(n), size):
            d = [0] * n
            for j, i in enumerate(choices):
                d[i] = (-1) ** j
            if alternating(d):
                for sign in (-1, 1):
                    a = tuple(sign * x for x in d)
                    lists[theta(a)].append(a)
    return {plus(a, b): (a, b) for t in range(1, n // 2 + 1)
            for a in lists[t] for b in lists[n - t] if any(plus(a, b))}


def walk(d):
    n = len(d)
    result = []
    for u in units(n):
        if 2 * u > n:
            continue
        values = []
        total = 0
        for x in action(d, u):
            total += x
            values.append(total)
        check(total == 0 and sum(values) % n == 0)
        mean = sum(values) // n
        result.extend(x - mean for x in values)
    return tuple(result)


def make_search(n):
    pairs = reflection_pairs(n)
    geom = geometric_blocks(n)
    rows = sorted(set(pairs) | geom)
    witnesses = [(z,) if z not in pairs else pairs[z] for z in rows]
    lookup = {walk(z): cert for z, cert in zip(rows, witnesses)}
    masks = [{-1: 0, 0: 0, 1: 0} for _ in walk(rows[0])]
    for index, z in enumerate(rows):
        for x, table in zip(walk(z), masks):
            table[x] |= 1 << index
    vectors = [walk(z) for z in rows]

    @lru_cache(None)
    def solve(v, count, limit):
        if count == 1:
            cert = lookup.get(v)
            if cert and (len(cert) == 2 or limit):
                return (cert,)
            return None
        possible = (1 << len(rows)) - 1
        for x, mask in zip(v, masks):
            if abs(x) > count:
                return None
            if abs(x) == count:
                possible &= mask[1 if x > 0 else -1]
            elif abs(x) == count - 1:
                possible &= ~mask[-1 if x > 0 else 1]
            if not possible:
                return None
        while possible:
            i = (possible & -possible).bit_length() - 1
            possible &= possible - 1
            rest = limit - int(len(witnesses[i]) == 1)
            if rest >= 0:
                tail = solve(minus(v, vectors[i]), count - 1, rest)
                if tail:
                    return (witnesses[i],) + tail
        return None

    return solve


def verify(d, cert, count):
    n = len(d)
    check(cert and len(cert) == count, d, cert)
    total = (0,) * n
    r = 0
    for item in cert:
        if len(item) == 1:
            check(item[0] in geometric_blocks(n))
            r += 1
        else:
            check(len(item) == 2 and all(alternating(x) for x in item))
            a, b = map(theta, item)
            check(a and a + b == n)
        for row in item:
            total = plus(total, row)
    check(total == d, total, d)
    return r


def run(n):
    solve = make_search(n)
    counts = Counter()
    ranks = Counter()
    initial = Counter()
    for d in representatives(n):
        c = hodge(d)
        count = (n - 1) // 2 - c
        check(max(map(abs, walk(d))) == count)
        for limit in range(3):
            cert = solve(walk(d), count, limit)
            if cert:
                break
        r = verify(d, cert, count)
        check(r == limit and 2 * count + 2 * r <= n - 1)
        counts[c, r] += 1
        for j in range(c + 1):
            ranks[j] += dimension(d)
            if not r or j <= c - r:
                initial[j] += dimension(d)
    check(n * ranks[0] == (n - 1) ** n - (n - 1))
    print("n", n, "orbits", sum(counts.values()))
    for c in range((n - 1) // 2):
        print(c, [counts[c, r] for r in range(3)], ranks[c], initial[c])


if __name__ == "__main__":
    geometry()
    for degree in (9, 11):
        run(degree)
