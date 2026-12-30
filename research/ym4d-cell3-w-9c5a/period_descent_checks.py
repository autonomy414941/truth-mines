"""Integer and Fraction checks for period_descent.md."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod, comb


def dist(a, b, p):
    return max(min((x-y) % p, (y-x) % p) for x, y in zip(a, b))


def connected_cover_cost_on_cycle(xs, p, r):
    # A connected union of j radius-r balls on a cycle is an arc of
    # length at most j(2r+1) sites (unless it fills the cycle).
    gaps = sorted(xs)
    largest = max(b-a for a, b in zip(gaps, gaps[1:]+[p+gaps[0]]))
    return (p-largest+1+2*r)//(2*r+1)


def brute_cost(xs, p, r):
    def ball(i):
        return {(i+j) % p for j in range(-r, r+1)}
    for n in range(1, p+1):
        for origins in combinations(range(p), n):
            covered = set().union(*(ball(i) for i in origins))
            if (xs <= covered and
                    sum((j-1) % p not in covered for j in covered) <= 1):
                return n
    raise AssertionError


def lifted_supports():
    for p in (8, 9):
        for n in (1, 2, 3, 4):
            for x in combinations(range(p), n):
                for r in (1, 2):
                    assert brute_cost(set(x), p, r) == connected_cover_cost_on_cycle(x, p, r)
    for r in (1, 2, 3):
        for x in combinations(range(-6, 7), 4):
            assert len({connected_cover_cost_on_cycle({j % p for j in x}, p, r)
                        for p in (101, 202, 303)}) == 1
    # Exact image translations for a lifted support crossing a seam in 4D.
    shape = {(0, 0, 0, 0), (-1, 0, -2, 0), (0, 1, 0, 0), (1, -1, 1, -1)}
    for p in (12, 24):
        orbit_hits = {frozenset(tuple((a-b) % p for a, b in zip(x, root))
                                for x in shape) for root in shape}
        assert len(orbit_hits) == len(shape)
        for x, y in product(shape, repeat=2):
            assert dist(x, y, p) == max(abs(a-b) for a, b in zip(x, y))
    # It is incorrect to retain just endpoints and neglect actual traversal.
    path = list(range(13))
    assert path[-1] % 12 == 0 and path[-1] % 24 != 0
    assert connected_cover_cost_on_cycle(set(path[:-1]), 12, 1) == 4
    # A large support can lose its orbit size by an exact symmetry.
    periodic = {0, 6}
    assert len({frozenset((i-j) % 12 for i in periodic) for j in periodic}) == 1
    print("small-cover enumeration, 4D seam lifts, wrapped path and stabilizer: OK")


def log_determinants():
    for p in range(3, 15):
        rho = F(3, 5)
        def walk(k, period):
            return sum(comb(k, j) for j in range(k+1)
                       if (2*j-k) % period == 0)*(rho/2)**k
        assert all(walk(k, p) == walk(k, 2*p) for k in range(p))
        assert walk(p, p)-walk(p, 2*p) == 2*(rho/2)**p
        # The first mismatch is nonzero even for a strictly massive symbol.
        diff = sum((walk(k, p)-walk(k, 2*p))/k for k in range(p, 5*p+1))
        assert 0 < diff <= rho**p/(1-rho)
    # A second check with a 2 by 2 internal block and a nonsymmetric hop.
    def multiply(a, b):
        return tuple(sum(a[2*i+k]*b[2*k+j] for k in (0, 1))
                     for i in (0, 1) for j in (0, 1))
    def pw(p, k):
        a = [(0,)*4]*p
        a[0] = (1, 0, 0, 1)
        steps = [(0, (1, 1, 1, 0)), (1, (2, 1, 0, 1)), (-1, (2, 0, 1, 1))]
        for _ in range(k):
            b = []
            for i in range(p):
                terms = [multiply(a[(i-j) % p], w) for j, w in steps]
                b.append(tuple(map(sum, zip(*terms))))
            a = b
        return a[0][0]+a[0][3]
    for p in (4, 7, 12):
        assert all(pw(p, k) == pw(2*p, k) for k in range(p))
        assert pw(p, p)-pw(2*p, p) == 2*(2**p+1)
    print("scalar and internal-block log traces including first winding: OK")


def recursion():
    # A worst-case exact recurrence, using powers of two for all envelopes.
    # Comparison in the test: error at i <=2^-T_i; amplification <=2^A_i.
    for ratios in [(3,)*8, (3, 3, 5, 5, 7, 7), (5, 5, 5, 5, 5)]:
        m = len(ratios)
        D = [prod(ratios[:i]) for i in range(m+1)]
        T = [32*2**i for i in range(m+1)]
        A = [1+i for i in range(m+1)]
        e = F(1, 2**T[m])
        v = F(0)
        accum = F(0)
        for i in range(m, 0, -1):
            assert 4*A[i] <= T[i-1]
            e = e*2**A[i]+F(1, 2**T[i-1])
            assert e <= F(1, 2**(T[i-1]//2))
            # A sum of scalar and coupling errors bounded by the same
            # envelope would only be smaller.
            v = ratios[i-1]**4*v+e
            accum += e*D[i-1]**4
        assert accum == v and v < F(1, 2**(T[0]//4))
    # An error summable in a per-site norm need not be summable in pressure.
    assert all(3**(4*j)*F(1, 3**j) == 27**j for j in range(20))
    assert F(1, 3)-F(1, 30) > F(1, 4) > F(1, 5)
    assert 4*F(1, 3) < 2
    # Unseen scalar with identical normalized one-site densities.
    for q in (2, 8, 16):
        d = 3**4
        beta_row = (F(1, 5), F(4, 5))
        for c in (1, 2):
            shifted = tuple(c*t for t in beta_row)
            assert tuple(t/sum(shifted) for t in shifted) == beta_row
        assert 16*(q*d)**4-(2*q*d)**4 == 0
        assert 16*2*(q*d)**4-(2*q*d)**4 == 16*(q*d)**4
    print("nonautonomous amplification, scalar accumulation and omitted volume factor: OK")


if __name__ == "__main__":
    lifted_supports()
    log_determinants()
    recursion()
