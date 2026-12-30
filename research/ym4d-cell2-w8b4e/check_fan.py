"""Exact fan loads and support tests for the anisotropic transport bound."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import log2, isqrt
from random import Random


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def scales(W):
    s = 1
    while s < W:
        yield s
        s *= 2


def fixed_ends():
    # Exact edge-use probabilities for a half-cell. Conditional on the
    # chosen midpoint, only the turn in the current stage matters.
    tested = 0
    for m in (2, 4, 8, 16, 32, 64):
        worst = 0
        lefts = range(m) if m < 32 else (0, 1, m//2, m-2, m-1)
        for a in lefts:
            counts = Counter()
            counts[0, a, 0] = m
            for z in range(m):
                for s in scales(m):
                    x = a if s == 1 else ((m-s)*a+s*z)//m
                    y = ((m-2*s)*a+2*s*z)//m
                    check(abs(x-y) <= 2*s)
                    for j in range(s):
                        i = s+j
                        counts[i, x, 0] += F(s-1-j, s)
                        counts[i, y, 0] += F(j+1, s)
                        for u in range(min(x, y), max(x, y)):
                            counts[i, u, 1] += F(1, s)
            check(sum(v for k, v in counts.items() if not k[2]) == m*m)
            check(sum(counts.values()) <= 3*m*m)
            cost = sum(F(v, m)**2 for v in counts.values())
            worst = max(worst, cost)
            check(cost <= 1+6*log2(m))
            tested += 1
        # A single midpoint gives no logarithmic worst-pair bound.
        if m >= 32:
            check(worst < m/2)
    print(tested, "exact half-cell loads, failure for fixed straight endpoints")


def width(N):
    return 2**max(0, N.bit_length()-2)


def probabilities(N, r):
    W = width(N)
    # Integer counts normalized separately by r at the end.
    A, K = Counter(), Counter()
    for y in range(r):
        lo = y//W
        for j in range(lo):
            K[0, j] += 1
            K[N, j] += 1
        if N == 1:
            A[0, y] += 1
            continue
        A[0, lo] += 1
        A[N-1, lo] += 1
        for i in range(W, N-W):
            A[i, y] += 1
        for s in scales(W):
            a, b = s*y//W, 2*s*y//W
            for j in range(s):
                i = s+j
                for t in (i, N-1-i):
                    A[t, a] += F(s-1-j, s)
                    A[t, b] += F(j+1, s)
                for t in (i, N-i):
                    for v in range(a, b):
                        K[t, v] += F(1, s)
    check(sum(A.values()) == N*r and sum(K.values()) == (r-1)*r)
    return tuple(sum(F(q, r)**2 for q in D.values()) for D in (A, K))


def outer():
    tests = 0
    for N in (*range(1, 18), 21, 31, 32, 33, 47, 63, 64):
        for r in sorted({1, 2, 4, 7, N//2+1, N, 2*N+1, 5*N}):
            a, k = probabilities(N, r)
            check(a <= 8*N*(1+log2(N))/r, N, r, a)
            check(k <= 16*r*(1+log2(N))/N, N, r, k)
            tests += 1
    # With a single abrupt initial and final turn the k load is Theta(r).
    N, r = 128, 256
    abrupt = 2*sum(F(i, r)**2 for i in range(r))
    check(abrupt > r/2)
    _, fan = probabilities(N, r)
    check(fan < abrupt/4, abrupt, fan)
    print(tests, "exact two-sided fan load checks; abrupt/fan", float(abrupt/fan))


def moves(N, r, seed):
    W = width(N)
    rng = Random(seed)
    y = rng.randrange(r)
    turns = [(0, y//W)]
    for s in scales(W):
        t = rng.randrange(s, 2*s)
        turns.append((t, 2*s*y//W-s*y//W))
    return turns, y


def geometry():
    rng = Random(97734)
    count = 0
    for _ in range(5000):
        m = 1 << rng.randrange(5, 22)
        N = rng.randint(1, m)
        h = rng.randint(1, N*isqrt(m))
        A = rng.randint(9, 40)
        r = max(1, h//A)
        left, y = moves(N, r, rng.randrange(2**32))
        check(sum(a for _, a in left) == y and 0 <= y < h)
        for pos, length in left[1:]:
            check(pos*2 < N)
            if length:
                check(length < h and length <= pos*isqrt(m), pos, length)
                check(length*N <= 8*pos*r)
            count += 1
        # Translate a right turn to its reflected vertex. Both chains
        # stay inside [0,N] and no interior column is used twice.
        locs = [p for p, v in left]
        check(len(set(locs+[N-p for p in locs])) == 2*len(locs))
    print(count, "recursion checks up to m=2^21")


def word_movement():
    # Moving turns out past preceding horizontal prefixes creates the
    # claimed subrectangles, with no assumption of commuting transports.
    # Use a nonabelian finite quaternion group on the coarse lattice.
    from check_transfer import multiply, inv
    rng = Random(85432)
    tested = 0
    for _ in range(350):
        N, r = rng.randint(2, 30), rng.randint(1, 18)
        x = [[rng.randrange(8) for _ in range(r)] for _ in range(N)]
        y = [[rng.randrange(8) for _ in range(r)] for _ in range(N+1)]

        def prod(v):
            f = 0
            for a in v:
                f = multiply(f, a)
            return f

        def rect(i, lo, hi):
            bottom = prod(row[lo] for row in x[:i])
            top = prod(row[hi] for row in x[:i])
            rgt = prod(y[i][lo:hi])
            lft = prod(y[0][lo:hi])
            return multiply(multiply(bottom, rgt), inv(multiply(lft, top)))

        def line(path):
            L = 0
            t = 0
            for p in range(N):
                if p in path:
                    L = multiply(L, prod(y[p][t:t+path[p]]))
                    t += path[p]
                L = multiply(L, x[p][t])
            return L

        turns, z = moves(N, r, rng.randrange(2**32))
        A = dict(turns)
        for p, v in turns[1:]:
            if not v:
                continue
            before = line(A)
            lo = A[0]
            A[0] += A.pop(p)
            after = line(A)
            # Rectangle is conjugated by the new common initial segment.
            q = prod(y[0][:lo])
            check(multiply(before, inv(after)) == multiply(
                multiply(q, rect(p, lo, lo+v)), inv(q)))
            tested += 1
        check(A[0] == z)
    print(tested, "Q8 turn exchanges passed")


def cluster_check():
    # Two paths may use the same group with different types. Compare the
    # full squared majorant with the connected-set exponential bound.
    from math import exp, sqrt, prod
    rng = Random(7880)
    universe = list(product(range(3), repeat=2))
    def pieces(S):
        left = set(S)
        while left:
            comp = {left.pop()}
            while True:
                added = {a for a in left if any(
                    abs(x-a[0])+abs(y-a[1]) == 1 for x, y in comp)}
                if not added:
                    break
                comp |= added
                left -= added
            yield tuple(comp)
    blocks = [list(pieces(s)) for k in range(1, 10)
              for s in combinations(universe, k)]
    for B in (40., 200., 10000.):
        for _ in range(50):
            m = rng.randint(2, int(B))
            p, q = [{i: rng.choice((1., 1./sqrt(m), 1./sqrt(m), 0.))
                     for i in universe} for _ in range(2)]
            def charge(c):
                if len(c) == 1:
                    return p[c[0]]*q[c[0]]/B
                return float(all(p[i]*q[i] for i in c))/B**len(c)
            total = sum(prod(map(charge, comp)) for comp in blocks)
            x = sum(charge([i]) for i in universe)
            y = sum(bool(p[i]*q[i]) for i in universe)/B**2
            check(total <= exp(x+16*y/(1-16/B))-1+1.e-12)
    print("150 mixed-label cluster enumerations passed")


if __name__ == "__main__":
    fixed_ends()
    outer()
    geometry()
    word_movement()
    cluster_check()
