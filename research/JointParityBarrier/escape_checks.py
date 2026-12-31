#!/usr/bin/env python3
"""Exact diagonal four-body escape. Uses no packages or random samples."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


def dot(x, y):
    return (x & y).bit_count() % 2


def outer(n, a, b):
    return sum(b << (n * i) for i in range(n) if a & (1 << i))


def diagonal(n):
    return sum(1 << ((n + 1) * i) for i in range(n))


def spectrum(n):
    """All nonconstant Fourier modes of the random rank-one walk."""
    N = 1 << n
    shifts = Counter(outer(n, a, b) for a in range(N) for b in range(N))
    modes = Counter()
    # For fixed a the average over b is 0 or 1.  Count the nonzero
    # linear forms in b, without looping over b for each matrix.
    for m in range(1, 1 << (n * n)):
        rows = [(m >> (n * i)) % N for i in range(n)]
        vals = [0]
        for row in rows:
            vals += [v ^ row for v in vals]
        reject = Q(N - vals.count(0), 2*N)
        if n <= 3:
            assert reject == Q(sum(c for d, c in shifts.items() if dot(m, d)), N*N)
        assert reject >= Q(1, 4)
        modes[reject] += 1
    assert min(modes) == Q(1, 4) and sum(modes.values()) == (1 << (n*n)) - 1
    return modes


def tight_assignments(n):
    """The honest linear table on YES, and its one-entry correction on NO."""
    N = 1 << n
    for s, t in product(range(N), repeat=2):
        z = outer(n, s, t)
        m = z ^ dot(s, t)
        assert dot(z, diagonal(n)) == dot(s, t)
        assert dot(m, diagonal(n)) == 0
        failures = 0
        for a, b in product(range(N), repeat=2):
            assert dot(z, outer(n, a, b)) == dot(a, s) * dot(b, t)
            failures += dot(m, outer(n, a, b)) != dot(a, s) * dot(b, t)
        energy = Q(4 * failures, 13 * N * N)
        assert energy == Q(dot(s, t), 13)


def exhaust(n):
    """All Boolean proof tables at n=1, and all matrix tables at n=2.

    Simultaneously varying U,V can save at most their unary penalty, so it
    suffices to minimize with honest U,V.  After translating C by the true
    linear table the optimum depends only on the parity of the input.
    """
    N = 1 << n
    B = 1 << (n * n)
    shifts = Counter(outer(n, a, b) for a in range(N) for b in range(N))
    trace = diagonal(n)
    best = [13*N*N*B, 13*N*N*B]
    for table in range(1 << B):
        def diff(d):
            return sum(((table >> j) ^ (table >> (j ^ d))) & 1 for j in range(B))
        local = 4 * sum(weight * diff(d) for d, weight in shifts.items())
        d0 = diff(trace)
        for p in (0, 1):
            score = local + N*N * (d0 if not p else B-d0)
            best[p] = min(score, best[p])
    assert best == [0, B*N*N]
    if n == 1:
        def val(h, i):
            return (h >> i) & 1
        for s, t in product(range(N), repeat=2):
            actual = 13*N*N*B
            for U, V, C in product(range(1 << N), range(1 << N), range(1 << B)):
                score = 0
                for a, b, z in product(range(N), range(N), range(B)):
                    score += 4 * (val(U, a) != dot(a, s))
                    score += 4 * (val(V, b) != dot(b, t))
                    score += 4 * ((val(C, z) ^ val(C, z ^ outer(n, a, b))) !=
                                  val(U, a) * val(V, b))
                    score += val(C, z) ^ val(C, z ^ trace)
                actual = min(actual, score)
            assert actual == best[dot(s, t)]
    print("exact minima", n, [str(Q(v, 13*N*N*B)) for v in best])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for n in (1, 2):
        exhaust(n)
    for n in range(1, 5):
        tight_assignments(n)
        modes = spectrum(n)
        print(n, sum(modes.values()), "nonconstant modes, minimum derivative rejection",
              min(modes))
    print("Adaptive proof assignment gives exact normalized gap 1/13.")
