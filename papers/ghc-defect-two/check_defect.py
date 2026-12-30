"""Exact height-two Dwork orbit checks and the 36th-root test.

Uses integer arithmetic and the Python standard library.
"""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import factorial, gcd, prod


def require(value, *details):
    if not value:
        raise ArithmeticError(details)


def units(n):
    return [u for u in range(n) if gcd(u, n) == 1]


def affine(d, u, t=0):
    return tuple(d[(u * j + t) % len(d)] for j in range(len(d)))


def orbit(d):
    return {affine(d, u, t) for u in units(len(d)) for t in range(len(d))}


def height(d):
    n = len(d)
    h = 0
    for u in units(n):
        walk = []
        s = 0
        for x in affine(d, u):
            s += x
            walk.append(s)
        require(s == 0 and sum(walk) % n == 0, d)
        mean = sum(walk) // n
        h = max(h, 2 * max(abs(x - mean) for x in walk))
    return h


def representatives(n):
    result = set()
    for word in combinations_with_replacement(range(n), n):
        if word[0] or word[1] or sum(word) % n:
            continue
        counts = Counter(word)
        if max(counts.values()) > counts[0]:
            continue
        d = tuple(counts[j] - 1 for j in range(n))
        if all(d >= affine(d, u, t) for u in units(n)
               for t in range(n) if d[t] == d[0]):
            if height(d) == 2:
                result.add(d)
    return result


def dimension(d):
    n = len(d)
    ways = factorial(n) // prod(factorial(t + 1) for t in d)
    size = len(orbit(d)) * ways * d.count(-1)
    require(size % n == 0)
    return size // n


def alternating(d):
    if not any(d) or max(map(abs, d)) > 1:
        return False
    for u in units(len(d)):
        w = [x for x in affine(d, u) if x]
        if any(a + b for a, b in zip(w, w[1:] + w[:1])):
            return False
    return True


def theta(d):
    return -sum(i * x for i, x in enumerate(d)) % len(d)


def sums_of_two(n):
    blocks = defaultdict(list)
    for k in range(2, n + 1, 2):
        for subset in combinations(range(n), k):
            a = [0] * n
            for rank, i in enumerate(subset):
                a[i] = (-1) ** rank
            if alternating(a):
                for sign in (-1, 1):
                    v = tuple(sign * x for x in a)
                    require(theta(v) != 0)
                    blocks[theta(v)].append(v)
    return {tuple(x + y for x, y in zip(a, b))
            for t, values in blocks.items() for a in values
            for b in blocks.get(-t % n, ())}


def small_blocks():
    # One free block in the reflection case. Use the grid of order 36.
    result = set()
    for i in range(0, 36, 2):
        for j in range(0, 36, 2):
            if i == j:
                continue
            result.add(tuple(int(k == i) - int(k == j) for k in range(36)))
            c = (i + j) // 2 % 18
            a = tuple(int(k in (i, j)) - int(k % 18 == c) for k in range(36))
            if sum(map(abs, a)) == 4 and alternating(a):
                result.add(a)
                result.add(tuple(-x for x in a))
    return result


def test_free_blocks(targets):
    blocks = small_blocks()
    require(len(blocks) == 612, len(blocks))
    for d in sorted(targets):
        w = tuple(d[k // 4] if k % 4 == 0 else 0 for k in range(36))
        matches = [b for b in blocks if alternating(tuple(x - y for x, y in zip(w, b)))]
        require(not matches, d, matches)
    print("36-grid blocks", len(blocks), "complements", 0)


def signed(n, positive, negative):
    x = Counter(i % n for i in positive)
    y = Counter(i % n for i in negative)
    return tuple(x[j] - y[j] for j in range(n))


def check(n):
    r = representatives(n)
    ok = r & sums_of_two(n)
    gaps = r - ok
    if n == 9:
        require(gaps == {signed(9, (0, 1, 7), (4, 5, 8)),
                         signed(9, (0, 1, 6), (4, 5, 7)),
                         signed(9, (0, 0, 3, 6), (2, 4, 5, 7))}, gaps)
        require(len(r) == 12, r)
        test_free_blocks(gaps)
    else:
        require(all(d.count(-1) == 2 for d in ok))
        require(all(d.count(-1) == 3 for d in gaps))
        require((len(r), len(gaps)) == {11: (7, 2), 13: (10, 4)}[n])
    require(max(orbit(signed(n, (0, 2, -4), (-1, 1, -2)))) in gaps)
    print(n, len(r), len(ok), len(gaps), sum(map(dimension, r)), sum(map(dimension, gaps)))
    for d in sorted(gaps):
        print("  ", d, "rank", d.count(-1), "dimension", dimension(d))


if __name__ == "__main__":
    print("n, height-two orbits, defect two, defect four, total dimension, gap dimension")
    for degree in (9, 11, 13):
        check(degree)
