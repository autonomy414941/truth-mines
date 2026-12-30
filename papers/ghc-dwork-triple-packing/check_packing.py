"""Exact Dwork support certificates from triples and residual pairs.

construct(word) first finds disjoint triples by a deterministic greedy rule.
verify independently checks the four-curve lists, the ungrouped pairs,
the entire end difference, the negation condition, and the height bound.
No optimality of this greedy rule is required by the asymptotic proof.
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


def triple_pack(r, s):
    """Consume the used copies. A fixed sum t determines the three images."""
    n = len(r)
    triples = []
    for t in range(n):
        mapped = [(t - 2 * j) % n for j in range(n)]
        eligible = [j for j in range(n) if r[j] and s[mapped[j]]]
        for i, a in enumerate(eligible):
            x = mapped[a]
            if not r[a] or not s[x]:
                continue
            for b in eligible[i+1:]:
                c = (t - a - b) % n
                y, z = mapped[b], mapped[c]
                if (c <= b or not r[b] or not r[c] or not s[y] or not s[z]
                        or x == y or y == z or z == x):
                    continue
                triples.append((a, b, c))
                for j in (a, b, c):
                    r[j] -= 1
                    s[mapped[j]] -= 1
                break
    return triples


def construct(word):
    n = len(word)
    d = jumps(word)
    r = [max(t, 0) for t in d]
    s = [max(-t, 0) for t in d]
    triples = triple_pack(r, s)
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
    return triples, pairs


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


def verify(word, triples, pairs):
    n = len(word)
    d = jumps(word)
    rank = d.count(-1)
    test = [0] * n
    inertia = Counter()
    available = d.copy()
    source = []
    for a, b, c in triples:
        pos = [a, b, c]
        neg = [(a + b + c - 2*x) % n for x in pos]
        require(all(0 <= x < n for x in pos) and len(set(pos+neg)) == 6)
        for x in pos:
            require(available[x] > 0)
            available[x] -= 1
        for x in neg:
            require(available[x] == -1)
            available[x] = 0
        # Initial entries 0,u,u,-v and increments u,v,-v,-u.
        u, v = b-a, a-c
        for x, t in [(0,u), (u,v), (u,-v), (-v,-u)]:
            source.append(((a+x) % n, (a+x+t) % n))
    require(len(source) == 4 * len(triples))
    for a, b in source + pairs:
        require(0 <= a < n and 0 <= b < n and a != b)
        test[a] += 1
        test[b] -= 1
        inertia[(b-a) % n] += 1
    require(test == d and all(inertia[j] == inertia[n-j] for j in inertia))
    require(len(pairs) <= 2 * (rank - 3 * len(triples)))
    cost = len(pairs) + 2 * len(triples)
    h = height(d)
    require(h <= cost and (n - 1 - cost) % 2 == 0, d, h, cost)
    return (n, rank, len(triples), len(pairs), cost, max(0, (n - 1 - cost) // 2),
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
    print("n, rank, triples, other curves, net cost, support step, Hodge step")
    rng = Random(20261230)
    for n in (101, 200, 401, 600, 809, 1009, 1600, 2027):
        sample = balanced([rng.randrange(n) for _ in range(n - 1)])
        print(*statistics(sample))
