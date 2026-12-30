"""Integer checks for the rank and midpoint conditions on Dwork characters."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import factorial, prod


def check(ok, *data):
    if not ok:
        raise ArithmeticError(*data)


def normalize(p, v, a, b):
    t = pow(b - a, -1, p)
    return tuple(sorted((x - a) * t % p for x in v))


def gap_test(p):
    # Five positions can be translated and scaled to contain 0 and 1.
    count = 0
    worst = 0
    for rest in combinations(range(2, p), 3):
        u = (0, 1) + rest
        span = min(max(t * (z - a) % p for z in u)
                   for t in range(1, p) for a in u)
        check(p - 1 - span >= 5, u)
        count += 1
        worst = max(worst, span)
    print("prime, sets containing zero and one, worst span", p, count, worst)


def lists(p, rank):
    for tail in combinations(range(2, p), rank - 2):
        s = (0, 1) + tail
        maps = {(a, b): normalize(p, s, a, b)
                for a in s for b in s if a != b}
        if min(maps.values()) != s:
            continue
        stabilizer = [(a, b) for (a, b), z in maps.items() if z == s]
        for prefix in combinations_with_replacement(
                [x for x in range(p) if x not in s], rank - 1):
            last = (sum(s) - sum(prefix)) % p
            if last in s or last < prefix[-1]:
                continue
            r = prefix + (last,)
            if all(r <= normalize(p, r, a, b) for a, b in stabilizer):
                yield r, s


def height_two_or_less(p, r, s):
    # The maximum comes just before a negative jump.
    # All unit orders include their reversals.
    for x in s:
        for u in range(1, p):
            a = sum((z - x) * u % p for z in r)
            b = sum((z - x) * u % p for z in s)
            check((a - b) % p == 0)
            if a - b > 2 * p:
                return False
    return True


def pair_sums(p, z):
    return {(a + b) % p for a, b in combinations(z, 2)}


def midpoint_masks(p, x, y, offset):
    for i, j in combinations(range(4), 2):
        for k in range(4):
            if (x[i] + x[j] - 2 * y[k]) % p == 0:
                yield ((1 << i) | (1 << j)) << offset | (1 << (4 - offset + k))


def classify(p, r, s):
    if pair_sums(p, r) & pair_sums(p, s):
        return 0
    a = list(midpoint_masks(p, r, s, 0))
    b = list(midpoint_masks(p, s, r, 4))
    if any(not (i & j) for i, j in combinations(a + b, 2)):
        return 1
    return 2


def summarize(p):
    counts = Counter()
    first = {}
    for r, s in lists(p, 4):
        h = height_two_or_less(p, r, s)
        c = classify(p, r, s)
        check(h or c == 2, p, r, s)
        counts[h, c] += 1
        if h:
            first.setdefault(c, (r, s))
    print(p, sum(counts.values()), *(counts[True, i] for i in range(3)),
          counts[False, 2])
    if p == 13:
        print("first of each kind at p=13", sorted(first.items()))


def star():
    r = [0, 0, 1, 4, 5, 11]
    s = [2, 6, 8, 10, 12, 9]
    check(height_two_or_less(13, r, s))
    theta = sorted((y-x) % 13 for x, y in zip(r, s))
    check(theta == [13 - z for z in reversed(theta)])
    print("six increments", theta)


def jump(r, s):
    return tuple(r.count(i) - s.count(i) for i in range(13))


def orbit(d):
    return {tuple(d[(i * u + k) % 13] for i in range(13))
            for u in range(1, 13) for k in range(13)}


def negative(d):
    return tuple(-x for x in d)


def subtract(d, a):
    return tuple(x - y for x, y in zip(d, a))


def height(r, s):
    t = max(sum((z - x) * u % 13 for z in r)
            - sum((z - x) * u % 13 for z in s)
            for x in s for u in range(1, 13))
    check(t % 13 == 0)
    return t // 13


def dimension(d):
    n = len(orbit(d)) * factorial(13)
    m = 13 * prod(factorial(x+1) for x in d)
    check(n % m == 0)
    return (n // m) * d.count(-1)


def thirteen():
    small = {q: [(r, s) for r, s in lists(13, q)
                 if height_two_or_less(13, r, s)] for q in range(2, 8)}
    qr = orbit(tuple(1 if j in [1, 3, 4, 9, 10, 12] else
                     -1 if j else 0 for j in range(13)))
    pair = list(combinations_with_replacement(range(13), 2))
    two = {jump(r, s) for r in pair for s in pair if (sum(r) - sum(s)) % 13 == 0}
    four = {subtract(a, b) for a in two for b in two}
    four.update(qr)
    for q in (3, 4):
        for r, s in small[q]:
            if q == 3 or classify(13, r, s) < 2:
                four.update(orbit(jump(r, s)))
                four.update(orbit(jump(s, r)))
    print("signed blocks of costs at most two, four", len(two), len(four))
    number, total = Counter(), Counter()
    for q in small:
        for r, s in small[q]:
            d = jump(r, s)
            h = height(r, s)
            check(h in (1, 2))
            if q == 2:
                cost = 2
            elif q == 3 or (q == 4 and classify(13, r, s) < 2) or d in qr:
                cost = 4
            else:
                cost = 6
            check((d in two) == (cost <= 2) and (d in four) == (cost <= 4))
            if cost == 6:
                check(any(subtract(d, z) in four for z in two), d)
            number[h, q, cost] += 1
            total[h, cost] += dimension(d)
    print("height, rank, minimum defect, count")
    for t in sorted(number):
        print(*t, number[t])
    print("height, minimum defect, total dimension")
    for t in sorted(total):
        print(*t, total[t])
    check(sum(total.values()) == 4699238544000)


if __name__ == "__main__":
    for prime in (13, 17, 19, 23):
        gap_test(prime)
    print("p, all, pair, midpoint only, height two excluded, higher")
    for prime in (13, 17, 19, 23):
        summarize(prime)
    star()
    thirteen()
