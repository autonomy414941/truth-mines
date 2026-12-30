"""Integer certificates for the Dwork support theorem. Only the standard library.

A jump vector has one entry for each nth root, in counterclockwise order.
The search is an accelerator. The final check uses only the jumps,
the defining alternating condition and the Fermat Hodge formula.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, gcd, prod


def require(test, *data):
    if not test:
        raise ArithmeticError(data)


@lru_cache(None)
def units(n):
    return tuple(a for a in range(1, n) if gcd(a, n) == 1)


def act(d, a=1, j=0):
    n = len(d)
    return tuple(d[(a * i + j) % n] for i in range(n))


def affine_orbit(d):
    return {act(d, a, j) for a in units(len(d)) for j in range(len(d))}


def representatives(n):
    # Put a most frequent letter at zero, then take the lexicographic maximum.
    for letters in combinations_with_replacement(range(n), n - 2):
        if sum(letters) % n:
            continue
        h = Counter((0, 0) + letters)
        if h[0] < max(h.values()):
            continue
        d = tuple(h[i] - 1 for i in range(n))
        if d == max(affine_orbit(d)):
            yield d


def hodge_minimum(d):
    n = len(d)
    minimum = n
    for a in units(n):
        for j in range(n):
            if d[j] != -1:
                continue
            total = sum(((i - j) * a % n) * (v + 1) for i, v in enumerate(d))
            require(total % n == 0)
            minimum = min(minimum, total // n - 1)
    require(0 <= 2 * minimum <= n - 2)
    return minimum


def weight(d):
    n = len(d)
    orderings = factorial(n) // prod(factorial(v + 1) for v in d)
    total = orderings * len(affine_orbit(d))
    require(total % n == 0)
    return (total // n) * d.count(-1)


def theta(d):
    return -sum(i * v for i, v in enumerate(d)) % len(d)


def alternates(d):
    for a in units(len(d)):
        jumps = [v for v in act(d, a) if v]
        if not jumps or any(abs(x) != 1 for x in jumps):
            return False
        if any(x + y for x, y in zip(jumps, jumps[1:] + jumps[:1])):
            return False
    return True


def blocks(n):
    out = defaultdict(list)
    for k in range(2, n + 1, 2):
        for loc in combinations(range(n), k):
            z = [0] * n
            for i, j in enumerate(loc):
                z[j] = (-1) ** i
            if alternates(z):
                for sign in (1, -1):
                    u = tuple(sign * v for v in z)
                    out[theta(u)].append(u)
    return out


def differences(a, b):
    return tuple(x - y for x, y in zip(a, b))


def heights(d):
    n = len(d)
    out = []
    for a in units(n):
        if a > n // 2:
            continue
        h = 0
        values = []
        for x in act(d, a):
            h += 2 * x
            values.append(h)
        require(sum(values) % n == 0, d)
        mean = sum(values) // n
        out.extend(v - mean for v in values)
    return tuple(out)


def make_search(n):
    f = blocks(n)
    singles = {heights(u): (u,) for u in f[n // 2]} if n % 2 == 0 else {}
    pairs = {}
    for t in range(1, n // 2 + 1):
        for u in f[t]:
            for v in f[n - t]:
                jumps = tuple(a + b for a, b in zip(u, v))
                if any(jumps):
                    pairs[jumps] = (u, v)
    vectors = [heights(d) for d in pairs]
    witnesses = list(pairs.values())
    two = dict(zip(vectors, witnesses))
    masks = [{-2: 0, 0: 0, 2: 0} for _ in vectors[0]]
    for i, v in enumerate(vectors):
        for b, table in zip(v, masks):
            table[b] |= 1 << i

    @lru_cache(None)
    def find(h, size):
        if size == 1:
            return singles.get(h)
        if size == 2:
            return two.get(h)
        candidates = (1 << len(vectors)) - 1
        for x, table in zip(h, masks):
            if abs(x) == size:
                candidates &= table[2 if x > 0 else -2]
            elif abs(x) == size - 2:
                candidates &= ~table[-2 if x > 0 else 2]
            if not candidates:
                return None
        while candidates:
            i = (candidates & -candidates).bit_length() - 1
            candidates &= candidates - 1
            tail = find(differences(h, vectors[i]), size - 2)
            if tail is not None:
                return witnesses[i] + tail
        return None

    return find


def exceptional_septic(d):
    # Translate by -2, then use the common intermediate list {1,3,5}/6.
    require(d == (1, 1, 0, -1, -1, 1, -1))
    r, s, u = {18, 30, 36}, {6, 12, 24}, {7, 21, 35}

    def block(p, q):
        return tuple(int(i in p) - int(i in q) for i in range(42))

    return act(d, 1, 2), (block(r, u), block(u, s))


def verify(d, certificate, size):
    require(certificate is not None and len(certificate) == size, d)
    m = len(certificate[0])
    require(m % len(d) == 0)
    b = m // len(d)
    expected = tuple(d[i // b] if i % b == 0 else 0 for i in range(m))
    result = [0] * m
    interior = Counter()
    for row in certificate:
        require(len(row) == m and alternates(row), row)
        require(theta(row) != 0, row)
        interior[theta(row)] += 1
        for i, v in enumerate(row):
            result[i] += v
    require(tuple(result) == expected, d, certificate)
    require(all(interior[t] == interior[m - t] for t in interior), d)


def check(n):
    find = make_search(n)
    counts, ranks = Counter(), Counter()
    for d in representatives(n):
        c = hodge_minimum(d)
        size = n - 1 - 2 * c
        h = heights(d)
        require(max(map(abs, h)) == size, d)
        cert = find(h, size)
        target = d
        if cert is None and n == 7:
            target, cert = exceptional_septic(d)
        verify(target, cert, size)
        counts[c] += 1
        for i in range(c + 1):
            ranks[i] += weight(d)
    require(n * ranks[0] == (n - 1) ** n + (-1) ** n * (n - 1), n)
    indices = range(n // 2)
    print(n, sum(counts.values()), [counts[i] for i in indices],
          [ranks[i] for i in indices], flush=True)


if __name__ == "__main__":
    print("degree, total orbits, exact counts by c, primitive ranks at steps >= c")
    for degree in (3, 4, 5, 6, 7, 8, 10, 12):
        check(degree)
