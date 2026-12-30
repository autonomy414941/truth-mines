"""Explicit Dwork support certificates via equal-sum pairs.

construct(word) returns the unmatched count per side and a list of pairs (a,b).
A pair means one rank-one system with inertia exponents (a,b-a,-b)/n.
The greedy matching is for examples. The asymptotic proof uses Pippenger.
No dependencies beyond the Python standard library.
"""

from collections import Counter
from itertools import product
from math import gcd
from random import Random


def require(test, *data):
    if not test:
        raise ArithmeticError(data)


def jumps(word):
    n = len(word)
    require(n >= 3 and sum(word) % n == 0, word)
    result = [-1] * n
    for x in word:
        result[x % n] += 1
    return result


def pair_list(counts, v):
    """All possible disjoint pairs summing to v for a fixed multiset."""
    n = len(counts)
    for i, multiplicity in enumerate(counts):
        if not multiplicity:
            continue
        j = (v - i) % n
        if i > j:
            continue
        copies = multiplicity // 2 if i == j else min(multiplicity, counts[j])
        for _ in range(copies):
            yield i, j


def construct(word):
    n = len(word)
    d = jumps(word)
    r = [max(t, 0) for t in d]
    s = [max(-t, 0) for t in d]
    pairs = []
    for v in range(n):
        if not any(s):
            break
        for (a, c), (b, e) in zip(pair_list(r, v), pair_list(s, v)):
            pairs.extend(((a, b), (c, e)))
            r[a] -= 1
            r[c] -= 1
            s[b] -= 1
            s[e] -= 1
    residual = sum(s)
    left = [j for j, t in enumerate(r) for _ in range(t)]
    right = [j for j, t in enumerate(s) for _ in range(t)]
    require(len(left) == len(right) == residual, word)
    y = 0
    for a, b in zip(left, right):
        z = (a - y) % n
        y = (y + b - a) % n
        if a != z:
            pairs.append((a, z))
        if z != b:
            pairs.append((z, b))
    require(2 * y % n == 0, y)
    return residual, pairs


def height(d):
    n = len(d)
    h = 0
    for u in range(1, n):
        if gcd(u, n) != 1:
            continue
        current = total = low = high = 0
        for j in range(n):
            current += d[u * j % n]
            total += current
            if current < low:
                low = current
            if current > high:
                high = current
        require(current == 0 and 2 * total % n == 0)
        mean2 = 2 * total // n
        h = max(h, mean2 - 2 * low, 2 * high - mean2)
    return h


def verify(word, residual, pairs):
    n = len(word)
    d = jumps(word)
    rank = d.count(-1)
    test = [0] * n
    inertia = Counter()
    for a, b in pairs:
        require(0 <= a < n and 0 <= b < n and a != b, a, b)
        test[a] += 1
        test[b] -= 1
        inertia[(b - a) % n] += 1
    require(test == d, test, d)
    require(all(inertia[j] == inertia[n - j] for j in inertia), inertia)
    require(0 <= residual <= rank and (rank - residual) % 2 == 0)
    cost = len(pairs)
    require(cost <= rank + residual)
    h = height(d)
    require(h <= cost and (n - 1 - cost) % 2 == 0, word, h, cost)
    return (n, rank, h, residual, cost, max(0, (n - 1 - cost) // 2),
            (n - 1 - h) // 2)


def balanced(prefix):
    return list(prefix) + [(-sum(prefix)) % (len(prefix) + 1)]


def statistics(word):
    return verify(word, *construct(word))


if __name__ == "__main__":
    total = 0
    for n in range(3, 8):
        for prefix in product(range(n), repeat=n - 1):
            statistics(balanced(prefix))
            total += 1
    print("verified", total, "small tuples")
    print("n, rank, height, unmatched per side, cost, support step, Hodge step")
    rng = Random(20261230)
    for n in (101, 200, 401, 600, 809, 1009, 1600, 2027):
        sample = balanced([rng.randrange(n) for _ in range(n - 1)])
        print(*statistics(sample))
