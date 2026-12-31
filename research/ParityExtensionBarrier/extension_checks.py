"""Exact finite checks of the parity obstruction and a data-rich escape."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def walsh(s, t):
    return (-1) ** ((s & t).bit_count() % 2)


def pattern(s, t):
    return walsh(s, t) * walsh(t, t)


def rank(matrix):
    """Exact elimination over the rationals."""
    A = [[Q(x) for x in row] for row in matrix]
    r = 0
    for j in range(len(A[0])):
        i = next((i for i in range(r, len(A)) if A[i][j]), None)
        if i is None:
            continue
        A[i], A[r] = A[r], A[i]
        A[r] = [x / A[r][j] for x in A[r]]
        for i in range(r + 1, len(A)):
            A[i] = [x - A[i][j] * y for x, y in zip(A[i], A[r])]
        r += 1
    return r


def guarded(p, ell):
    N = 1 << p
    P = [[pattern(s, t) for t in range(N)] for s in range(N)]
    for t in range(N):
        assert P[t][t] == 1
        for u in range(N):
            assert sum(row[t] * row[u] for row in P) == N * (t == u)
        g = int(walsh(t, t) == 1)
        for z in range(1 << ell):
            x = t | (g << p) | (z << (p + 1))
            for s in range(N):
                assert walsh(s | (1 << p), x) == -P[s][t]
    # The hypotheses permit extra zeros and very uneven positive entries.
    for M in ([[int(x == 1) for x in row] for row in P],
              [[(s + 2*t + 1) if s <= t and P[s][t] == 1 else 0
                for t in range(N)] for s in range(N)]):
        assert rank(M)**2 >= N


def marginal(n, support, parity):
    """Unnormalized reduction of the flat even/odd pure state."""
    mask = sum(1 << i for i in support)
    words = [x for x in range(1 << n) if x.bit_count() % 2 == parity]
    return Counter((x & mask, y & mask) for x in words for y in words
                   if ((x ^ y) & ~mask) == 0)


def explicit_wrong(n):
    for k in range(n):
        for support in combinations(range(n), k):
            assert marginal(n, support, 0) == marginal(n, support, 1)
    assert marginal(n, range(n), 0) != marginal(n, range(n), 1)


def truth_tables(n, k):
    """Enumerate ground strings, including noncode strings, for every mask."""
    assert 3 <= k <= n
    blocks = [sum(1 << i for i in range(j, n, k)) for j in range(k)]
    coordinates = [s for block in blocks for s in range(1, 1 << n) if s & ~block == 0]
    pos = {s: 1 << i for i, s in enumerate(coordinates)}
    pos[0] = 0
    checks = {pos[a] ^ pos[b] ^ pos[a ^ b] for a in coordinates for b in coordinates
              if a != b and a ^ b in pos}
    assert all(x.bit_count() == 3 for x in checks)
    encode = {x: sum(pos[s] for s in coordinates if walsh(s, x) == -1)
              for x in range(1 << n)}
    parent = {y for y in range(1 << len(coordinates))
              if all(walsh(row, y) == 1 for row in checks)}
    assert len(parent) == 1 << n and parent == set(encode.values())
    for s in range(1 << n):
        final = sum(pos[s & block] for block in blocks)
        assert final.bit_count() <= k
        assert {y for y in parent if walsh(final, y) == 1} == {
            encode[x] for x in encode if walsh(s, x) == 1}
    print(f"tables n={n}, K={k}, m={len(coordinates)}, parent checks={len(checks)}")


def dimensions():
    n, m, k = 128, 256, 3
    D = sum(comb(m, j) * 3**j for j in range(k + 1))
    L = 1 << ((D*D).bit_length())
    assert D*D < L <= 2*D*D
    assert D <= (1+3*m)**k
    assert 4 * ((1+3*m)**k)**4 < 2**n
    assert 2**n // (2*L) > D**2
    print(f"obstruction n={n}, m={m}, K={k}, Pauli dimension={D}, suffix={L.bit_length()-1}")


if __name__ == "__main__":
    for p in range(6):
        guarded(p, 2)
    for n in range(2, 7):
        explicit_wrong(n)
    print("guarded Walsh matrices and all proper parity marginals passed")
    for n in range(3, 7):
        truth_tables(n, 3)
    dimensions()
