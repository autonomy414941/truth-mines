"""Finite checks for the Hadamard wire bound. Uses only the standard library."""

from collections import Counter
from itertools import product
from math import isqrt
from random import Random


def ceildiv(a, b):
    return (a+b-1)//b


def mul(x, y, a):
    # Binary or quaternary field, x^2 + x + 1 in degree two.
    assert a in (1, 2)
    z = 0
    while y:
        z ^= x if y & 1 else 0
        x <<= 1
        if x >= 1 << a:
            x ^= 3 if a == 1 else 7
        y >>= 1
    return z


def scale(u, s, a):
    z, i = 0, 0
    mask = (1 << a)-1
    while u:
        z |= mul(u & mask, s, a) << i
        u >>= a
        i += a
    return z


def dot(u, v, a):
    z = 0
    mask = (1 << a)-1
    while u and v:
        z ^= mul(u & mask, v & mask, a)
        u >>= a
        v >>= a
    return z


def outer(u, v, m, n, a):
    return sum(scale(u, (v >> (a*j)) % (1 << a), a) << (a*m*j)
               for j in range(n))


def directions(s, a):
    Q, size = 1 << a, 1 << (s*a)
    P = []
    for u in range(1, size):
        for v in range(size):
            if dot(u, v, a) == 1:
                continue
            perm = tuple(x ^ scale(u, dot(v, x, a), a) for x in range(size))
            assert perm[0] == 0 and len(set(perm)) == size
            if a == 1:
                assert all(perm[perm[x]] == x for x in range(size))
            P.append(perm)
    assert len(P) == (size-1) * (size-size//Q)
    for x in range(1, size):
        cnt = Counter(p[x] for p in P)
        for y in range(1, size):
            assert cnt[y]*Q*(size-1) >= (Q-1)*len(P)
            if Q == 2:
                assert cnt[y]*2*(size-1) == len(P)*(1+(size-1)*(x == y))
    return P


def rank(x, m, n, a):
    span = {0}
    r = 0
    for j in range(n):
        col = (x >> (a*m*j)) % (1 << (a*m))
        if col not in span:
            span = {v ^ scale(col, c, a)
                    for c in range(1 << a) for v in span}
            r += 1
    assert len(span) == 1 << (a*r)
    return r


def translation_and_fibres(m, n, a):
    # All Fourier coefficients and all last-column truncations.
    X = range(1 << (a*m*n))
    U, V = range(1 << (a*m)), range(1 << (a*n))
    step = Counter(outer(u, v, m, n, a) for u in U for v in V)
    assert sum(step.values()) == len(U)*len(V)
    assert step[0] == len(U)+len(V)-1
    assert all(c == (1 << a)-1 for z, c in step.items() if z)
    for h in X:
        r = rank(h, m, n, a)
        char_sum = 0
        for delta, count in step.items():
            b = dot(h, delta, a)
            tr = b if a == 1 else b ^ mul(b, b, a)
            assert tr in (0, 1)
            char_sum += count*(-1)**tr
        assert char_sum*(1 << (a*r)) == len(U)*len(V)
    sizes = set()
    for bits in range(a*m):
        mask = (len(X) >> bits)-1
        for u in range(1, len(U)):
            counts = Counter(outer(u, v, m, n, a) & mask for v in V)
            assert len(set(counts.values())) == 1
            assert (1 << (a*(n-1))) <= len(counts) <= 1 << (a*n)
            assert len(counts) & (len(counts)-1) == 0
            sizes.add(len(counts))
    print("Q, m, n, characters, projected fibre sizes",
          1 << a, m, n, len(X), sorted(sizes))


def psd(A):
    # Fraction-free elimination by positive pivots. A zero diagonal
    # of a positive semidefinite matrix requires its whole row to vanish.
    n, den, rank_count = len(A), 1, 0
    for k in range(n):
        pivot = A[k][k]
        assert pivot >= 0
        if not pivot:
            assert not any(A[k][k:])
            continue
        for i in range(k+1, n):
            for j in range(i, n):
                v = pivot*A[i][j] - A[k][i]*A[k][j]
                assert v % den == 0
                A[i][j] = v//den
        den = pivot
        rank_count += 1
    return rank_count


def star(x, y):
    return abs(x[1]-y[1]) if x[0] == y[0] else x[1]+y[1]


def total_mean(points):
    # The second coordinate is the radius multiplied by list length.
    arm, r = 0, 0
    for i, s in points:
        if arm == i:
            r += s
        elif r >= s:
            r -= s
        else:
            arm, r = i, s-r
    return arm, r


def full_operator():
    X, U, nz = range(16), range(4), range(1, 4)
    P = directions(2, 1)
    mul2 = {(p, q): outer(p, q, 2, 2, 1) for p in U for q in U}
    edges = list(product(X, nz, nz))
    idx = {e: i for i, e in enumerate(edges)}
    N = len(edges)
    T = [[0]*N for _ in range(N)]
    images = [[] for _ in X]
    for L, R, u, v in product(P, P, U, U):
        # Independently reconstruct the action by its four basis images.
        base = [mul2[L[1 << (i % 2)], R[1 << (i//2)]] for i in range(4)]
        perm = []
        for x in X:
            z = mul2[u, v]
            for k in range(4):
                if x >> k & 1:
                    z ^= base[k]
            perm.append(z)
            images[x].append(z)
        assert len(set(perm)) == 16
        for i, (x, p, q) in enumerate(edges):
            y, r, s = perm[x], L[p], R[q]
            assert perm[x ^ mul2[p, q]] == y ^ mul2[r, s]
            T[i][idx[y, r, s]] += 1
    D = len(images[0])
    assert D == 576 and N == 144
    assert all(sum(row) == D for row in T)
    assert all(T[i][j] == T[j][i] for i in range(N) for j in range(N))
    ranks = [psd([[(i == j)*(D//2)+sign*(T[i][j]-D//N)
                   for j in range(N)] for i in range(N)]) for sign in [-1, 1]]
    # Negative controls. Translations fix the direction. Linear parts
    # alone fix the zero base point, hence both omit needed mixing.
    assert {z ^ 0 for z in set(mul2.values())} != set(X)
    assert all(p[0] == 0 for p in P)
    assert len(set((p, q) for _, p, q in edges)) > 1
    print("Full step operator dimension, denominator, PSD ranks", N, D, ranks)
    rng = Random(941)
    for trial in range(48):
        f = [(rng.randrange(7), rng.randrange(120)) for _ in X]
        if trial == 0:
            f = [(0, 1 << 19)] + [(1, 1)]*15
        h = [star(f[x], f[x ^ mul2[p, q]]) for x, p, q in edges]
        assert sum(star(x, y)**2 for x in f for y in f)*N <= (
            2*sum(v*v for v in h)*len(X)**2)
        g = [total_mean(f[y] for y in images[x]) for x in X]
        new = [star(g[x], g[x ^ mul2[p, q]]) for x, p, q in edges]
        assert all(v <= sum(c*z for c, z in zip(row, h))
                   for v, row in zip(new, T))
        move = sum(star(f[x], f[y]) for x in X for y in images[x])
        assert move*N <= 5*sum(h)*len(X)*D
        assert sum(star((i, D*r), g[x]) for x, (i, r) in enumerate(f)) <= move
    print("Coupled smoothing on star trees", 48)
    # Exact cut comparison, including a check of the best scalar factor.
    nbr = [sum(1 << (x ^ mul2[u, v]) for u in nz for v in nz) for x in X]
    num, den = 0, 1
    for mask in range(1, 1 << 16):
        j = mask.bit_count()
        if j == 16:
            continue
        cut = sum((nbr[x] & mask).bit_count() for x in X if not mask >> x & 1)
        a, b = j*(16-j)*9, cut*16
        assert a <= 2*b
        if a*den > b*num:
            num, den = a, b
    assert 8*num == 9*den
    # The unsmoothed 16-cube coordinate cut has ratio 8 > sqrt(16).
    dimension = 16
    assert dimension//2 > isqrt(dimension)
    print("Nonconstant scalar cuts, largest ratio", (1 << 16)-2, "9/8")


def toy_layer(drop):
    """A tiny layer using the direct two-step comparison (alpha = 2).
    Certify (5) by exact path loads here, including edge multiplicities.
    This stronger comparison for arbitrary metrics is only a small test.
    """
    X, U = range(16 >> drop), range(4)
    M, Q, R = len(X)*len(U), 2, 6
    mask = len(X)-1
    delta = {(p, q): outer(p, q, 2, 2, 1) & mask for p in U for q in U}
    bases = [(p, q) for p, q in product(range(1, 4), repeat=2) if p != q]
    assert len(bases) == 6
    H, L, ends, total = Counter(), Counter(), Counter(), 0
    for x, a, b, z, (p, q), v, w in product(X, U, U, U, bases, U, U):
        total += 1
        y = x ^ delta[p, v]
        t = y ^ delta[q, w]
        ends[(x, a), (t, b)] += 1
        for i, u in [(x, a), (x, p), (y, p), (y, q), (t, q), (t, b)]:
            L[i, u, z] += 1
        H[p, x, y] += 1
        H[q, y, t] += 1
    assert len(ends) == M*M and len(set(ends.values())) == 1

    def certify(block, labels, loads, copies):
        slots = {v: i for i, v in enumerate(labels)}
        n = len(labels)
        assert n & (n-1) == 0
        flow = Counter()
        for x, y in product(labels, repeat=2):
            f = loads[block, x, y]
            i, j = slots[x], slots[y]
            for h in (i, j):
                flow[h, h] += f  # Q-parallel spokes
            for bit in range(n.bit_length()-1):
                if (i ^ j) >> bit & 1:
                    t = i ^ (1 << bit)
                    flow[min(i, t), max(i, t)] += f
                    i = t
            assert i == j
        for (i, j), f in flow.items():
            weight = Q if i == j else 1
            assert f*M <= total*R*copies*weight
        return sum(f*M > total*copies*(Q if i == j else 1)
                   for (i, j), f in flow.items())

    failures = sum(certify(x, U, L, 4) for x in X)
    for u in range(1, 4):
        free = set(X)
        while free:
            x = min(free)
            labels = sorted({x ^ delta[u, v] for v in U})
            assert set(labels) <= free
            free.difference_update(labels)
            failures += certify(u, labels, H, 1)
    # Every tree edge has at most R leaf descendants. Moving both
    # endpoints gives load at most 2/M, equal to Q/M for the stalk.
    assert all(2*r <= Q*R for r in range(1, R+1))
    assert failures > 0  # Same path prescription without replication.
    print("Layer labels, exact paths, overloaded edges with R reset to 1",
          M, total, failures)


def modular():
    # Test a contraction with a cancelling internal summation.
    # J(x,y,z) = sum_i A(F(x,y),i) (A^-1)(i,z).
    A = [[1, 1], [1, 0]]
    inv = [[0, 1], [1, -1]]
    tested = rejected = 0
    for p, truth, x, y in product((2, 3, 5, 7), range(16), range(2), range(2)):
        bit = (truth >> (2*x+y)) & 1
        counts, good = [0, 0], [0, 0]
        for i, z, t, s in product(range(p+1), repeat=4):
            ok = (i < 2 and z < 2 and t < A[bit][i] % p and s < inv[i][z] % p)
            counts[z if ok else 0] += 1
            if ok:
                good[z] += 1
            else:
                rejected += 1
        assert all(counts[j] % p == good[j] % p == int(j == bit) for j in range(2))
        assert sum(counts) == (p+1)**4 and (sum(counts)-sum(good)) % p == 0
        tested += 1
    assert rejected
    print("Modular truth-table inputs, rejected tuples", tested, rejected)


def recursion():
    # Exact integer bounds on the child indices, rounding and slack.
    for k in [*range(65, 10001), *(2**i+j for i in range(12, 141)
                                      for j in (-1, 0, 1))]:
        lo, hi = 1, 1
        while hi**3 < k:
            hi *= 2
        while hi > lo:
            x = (lo+hi)//2
            if x**3 >= k:
                hi = x
            else:
                lo = x+1
        m = lo
        n = ceildiv(k-m, m)
        assert 2 <= m < n < k and k-m <= m*n < k
        assert n**4 <= k**3
        t = (m*m-1).bit_length()+4
        assert (m+1)**2*m <= 2**(2*(t-1))
        # Uniform majorant of R using c_j <= 1+1/j.
        top = (m+1)*(n+1)*((1+m)*(isqrt(m)+1+4+10*t)+m)
        R = ceildiv(top, m*m*n)
        assert isqrt(m) <= R <= isqrt(m)+32*t
    print("Child and absorption bounds checked up to 141-bit indices")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires assertions.")
    for a, s in [(1, 3), (1, 4), (2, 2)]:
        print("Field order, dimension, shears", 1 << a, s, len(directions(s, a)))
    for args in [(2, 2, 1), (2, 3, 1), (3, 3, 1), (2, 2, 2)]:
        translation_and_fibres(*args)
    full_operator()
    for drop in (0, 1):
        toy_layer(drop)
    modular()
    recursion()
