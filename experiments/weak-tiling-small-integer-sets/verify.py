#!/usr/bin/env python3
"""Exact checks for weak tiling by sets of at most seven residues.

Usage: python3 -E -B -O verify.py [NMAX] [PMAX]    (defaults 30 and 16)

For every N <= NMAX and every A in Z_N with 0 in A and 2 <= |A| <= 7, the
program finds an exact witness.  Let L = lcm S_N(A).  If A is not injective
modulo L, (F5) of the README rules out a weak tiling.  Otherwise A mod L
lies in Z_L and gets one of two witnesses there:

* a tiling complement B, built as in Coven and Meyerowitz, with A + B = Z_L
  checked by counting, and lifted to Z_N and checked again; or
* a function g: Z_L -> Z with g >= 0, sum(g) < |A| g(0), and Phi_s | G(X)
  for every s in S, where G is the mask polynomial of g.  By the
  inequality of Section 2 of the README, such a g rules out a weak tiling.

The functions g are the ones the proof produces: autocorrelations of
fibre sets (Section 3) and the hexagon function (Section 5).  For every
tile the program also checks that no candidate function passes, as the
inequality requires; for fibre sets this already follows from (T1).  For
N = p^m <= PMAX it runs the same test on all subsets with 0 in A and at
least two points, with fibre sets alone (Corollary 5).

It also classifies the minimal vanishing sums of at most seven 30th roots
of unity and runs control checks.  Every check raises on failure.
"""
import sys
from itertools import combinations, combinations_with_replacement

CHECKS = [0]


class CheckFailed(Exception):
    pass


def check(cond, msg):
    CHECKS[0] += 1
    if not cond:
        raise CheckFailed(msg)


# ---------------------------------------------------------------- arithmetic

def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def vp(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def gcd_(a, b):
    while b:
        a, b = b, a % b
    return a


def lcm(a, b):
    x, y = a, b
    while y:
        x, y = y, x % y
    return a // x * b


CYC = {}


def cyclotomic(s):
    """Integer coefficients of Phi_s, lowest degree first."""
    if s in CYC:
        return CYC[s]
    num = [-1] + [0] * (s - 1) + [1]
    for d in range(1, s):
        if s % d == 0:
            num = exact_quotient(num, cyclotomic(d))
    CYC[s] = num
    return num


def exact_quotient(num, den):
    num = list(num)
    dd = len(den) - 1
    q = [0] * (len(num) - dd)
    for i in range(len(num) - 1, dd - 1, -1):
        c = num[i]
        if c:
            q[i - dd] = c
            for j in range(dd + 1):
                num[i - dd + j] -= c * den[j]
    if any(num[:dd]):
        raise CheckFailed("inexact cyclotomic division")
    return q


def phi_divides(weights, s):
    """Phi_s divides sum_n weights[n] X^n, for a dict n -> integer."""
    c = [0] * s
    for n, w in weights.items():
        c[n % s] += w
    den = cyclotomic(s)
    dd = len(den) - 1
    for i in range(s - 1, dd - 1, -1):
        x = c[i]
        if x:
            for j in range(dd + 1):
                c[i - dd + j] -= x * den[j]
    return not any(c[:dd])


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


class Ring:
    """Z_N with a fast modular filter for cyclotomic divisibility.

    A prime P = 1 mod N carries an element x of order N; x^(N/s) is a root
    of Phi_s modulo P.  A nonzero value of A at that root proves that Phi_s
    does not divide A(X).  A zero value is confirmed by exact division.
    """

    def __init__(self, N):
        self.N = N
        self.divs = [s for s in divisors(N) if s > 1]
        P = N * (10 ** 9 // N + 1) + 1
        while not is_prime(P):
            P += N
        primes = list(factor(N))
        b = 2
        while True:
            x = pow(b, (P - 1) // N, P)
            if all(pow(x, N // q, P) != 1 for q in primes):
                break
            b += 1
        # the twelve bases of is_prime decide primality below
        # 3.18e23 (Sorenson and Webster, arXiv:1509.00864)
        check(P < 3 * 10 ** 23, "modulus beyond the deterministic range")
        self.P = P
        self.pw = [pow(x, a, P) for a in range(N)]

    def S(self, A):
        N, P, pw = self.N, self.P, self.pw
        out = []
        for s in self.divs:
            t = N // s
            if sum(pw[t * a % N] for a in A) % P == 0:
                if phi_divides({a: 1 for a in A}, s):
                    out.append(s)
        return out


# ---------------------------------------------------- Coven-Meyerowitz data

def prime_power_part(S):
    return [s for s in S if len(factor(s)) == 1]


def t1_t2(A, S):
    pp = prime_power_part(S)
    prod = 1
    for s in pp:
        prod *= next(iter(factor(s)))
    t1 = prod == len(A)
    by_prime = {}
    for s in pp:
        by_prime.setdefault(next(iter(factor(s))), []).append(s)
    Sset = set(S)
    t2 = True
    primes = sorted(by_prime)
    for r in range(2, len(primes) + 1):
        for ps in combinations(primes, r):
            stack = [(0, 1)]
            while stack:
                i, acc = stack.pop()
                if i == len(ps):
                    if acc not in Sset:
                        t2 = False
                    continue
                for s in by_prime[ps[i]]:
                    stack.append((i + 1, acc * s))
    return t1, t2


def fibre_set(N, levels):
    """Sum of the fibre sets {c p^(e-1) N_p' : 0 <= c < p} over (p, e)."""
    B = [0]
    for p, e in levels:
        step = p ** (e - 1) * (N // p ** vp(N, p))
        B = [(b + c * step) % N for b in B for c in range(p)]
    return B


def cm_complement(N, S):
    """Coven-Meyerowitz complement inside Z_N: one factor per prime power
    p^e | N that is not a cyclotomic divisor of A."""
    Sset = set(S)
    levels = [(p, e) for p, a in factor(N).items() for e in range(1, a + 1)
              if p ** e not in Sset]
    return fibre_set(N, levels)


def is_tiling(N, A, B):
    seen = [0] * N
    for a in A:
        for b in B:
            seen[(a + b) % N] += 1
    return all(x == 1 for x in seen)


def autocorrelation(N, B):
    g = {}
    for b in B:
        for c in B:
            d = (b - c) % N
            g[d] = g.get(d, 0) + 1
    return g


HEXAGON = (4, 3, 1, 0, 1, 3)


DODECAGON = (12, 5, 6, 2, 0, 5, 0, 5, 0, 2, 6, 5)


def hexagon(N):
    return {h * N // 6: w for h, w in enumerate(HEXAGON) if w}


def certifies(g, S, k):
    """g >= 0, g(0) > 0, sum g < k g(0), and Phi_s | G for all s in S."""
    if any(w < 0 for w in g.values()) or g.get(0, 0) <= 0:
        return False
    if sum(g.values()) >= k * g[0]:
        return False
    return all(phi_divides(g, s) for s in S)


def covers(N, S, bound):
    """Families of levels (p, e) with prod p < bound such that every s in S
    has v_p(s) = e for some member; smallest product first."""
    cand = [(p, e) for p, a in sorted(factor(N).items())
            for e in range(1, a + 1)]
    found = []

    def rec(i, chosen, prod):
        if all(any(vp(s, p) == e for p, e in chosen) for s in S):
            found.append((prod, list(chosen)))
        for j in range(i, len(cand)):
            p, e = cand[j]
            if prod * p < bound:
                chosen.append(cand[j])
                rec(j + 1, chosen, prod * p)
                chosen.pop()

    rec(0, [], 1)
    found.sort()
    return [c for _, c in found]


def classify(ring, A, S, allow_hexagon=True):
    """Return ('tile', B) or ('cover', levels) or ('hexagon', None)."""
    N, k = ring.N, len(A)
    t1, t2 = t1_t2(A, S)
    cover_list = covers(N, S, k)
    hex_ok = allow_hexagon and N % 6 == 0 and certifies(hexagon(N), S, k)
    cover_ok = []
    for levels in cover_list:
        B = fibre_set(N, levels)
        check(len(set(B)) == len(B), "fibre set has repeated elements")
        cover_ok.append((levels, certifies(autocorrelation(N, B), S, k)))
        check(cover_ok[-1][1], "fibre autocorrelation fails for a cover")
    if t1 and t2:
        B = cm_complement(N, S)
        check(len(A) * len(B) == N and is_tiling(N, A, B),
              "T1 and T2 hold but the CM complement fails for %r mod %d" % (A, N))
        # a tile weakly tiles, so no function may certify the opposite
        check(not cover_ok and not hex_ok,
              "a certificate passes for the tile %r mod %d" % (A, N))
        return "tile", B
    if cover_ok:
        return "cover", cover_ok[0][0]
    if hex_ok:
        return "hexagon", None
    raise CheckFailed("no witness for %r mod %d, S = %r" % (A, N, S))


# ------------------------------------------------------- the main census

def census(nmax):
    """Every A in Z_N with 0 in A and 2 <= |A| <= 7, for 2 <= N <= nmax.

    Let L = lcm S_N(A) (1 if S is empty).  If A is not injective modulo L,
    (F5) rules out a weak tiling ('collision').  Otherwise A mod L lies in
    Z_L with the same S and lcm L; it gets a witness there, and a tiling
    complement is lifted to Z_N and checked by counting.
    """
    rings = {}
    memo = {}
    counts = {}

    def ring(n):
        if n not in rings:
            rings[n] = Ring(n)
        return rings[n]

    for N in range(2, nmax + 1):
        for k in range(2, 8):
            if k > N:
                break
            for rest in combinations(range(1, N), k - 1):
                A = (0,) + rest
                S = ring(N).S(A)
                L = 1
                for s in S:
                    L = lcm(L, s)
                if L == N:
                    kind, _ = classify(ring(N), A, S)
                else:
                    red = sorted({a % L for a in A})
                    if len(red) < k:
                        kind = "collision"
                    else:
                        red = tuple(sorted((r - red[0]) % L for r in red))
                        key = (L, red)
                        if key not in memo:
                            check(ring(L).S(red) == S, "S changes under (F5)")
                            memo[key] = classify(ring(L), red, S)
                        kind, B = memo[key]
                        if kind == "tile":
                            C = [b + L * m for b in B for m in range(N // L)]
                            check(is_tiling(N, A, C),
                                  "lifted complement fails for %r mod %d" % (A, N))
                key = (k, kind)
                counts[key] = counts.get(key, 0) + 1
    return counts


def prime_power_census(pmax):
    """Corollary 5: in Z_{p^m} every weak tile tiles (fibre sets suffice)."""
    out = {}
    for N in range(2, pmax + 1):
        if len(factor(N)) != 1:
            continue
        ring = Ring(N)
        for k in range(2, N + 1):
            for rest in combinations(range(1, N), k - 1):
                A = (0,) + rest
                S = ring.S(A)
                kind, _ = classify(ring, A, S, allow_hexagon=False)
                out[(N, kind)] = out.get((N, kind), 0) + 1
    return out


# ------------------------------------------ minimal vanishing sums in mu_30

R30 = Ring(30)


def vanishes30(ms):
    """The sum of zeta_30^t over the multiset ms is zero."""
    if sum(R30.pw[t] for t in ms) % R30.P:
        return False
    w = {}
    for t in ms:
        w[t] = w.get(t, 0) + 1
    return phi_divides(w, 30)


def minimal_vanishing_30(wmax):
    """Rotation classes of minimal vanishing multisets of 30th roots."""
    classes = {}
    for w in range(1, wmax + 1):
        for rest in combinations_with_replacement(range(30), w - 1):
            ms = (0,) + rest
            if not vanishes30(ms):
                continue
            minimal = True
            for r in range(1, w):
                for sub in combinations(range(w), r):
                    if vanishes30(tuple(ms[i] for i in sub)):
                        minimal = False
                        break
                if not minimal:
                    break
            if minimal:
                canon = min(tuple(sorted((x + c) % 30 for x in ms))
                            for c in range(30))
                classes[canon] = w
    return classes


def shadow(template, p):
    counts = [0] * p
    for t in template:
        counts[t % p] += 1
    return tuple(sorted(counts, reverse=True))


# ----------------------------------------------------------------- controls

def controls():
    # The hexagon function is a nonnegative profile with y(0) = 1, mass 3 and
    # Fourier support in the orders {1, 6} of Z_6.  It would be a weak tiling
    # of a two-point set with S = {6}, and no such set exists.
    y = {h: w for h, w in enumerate(HEXAGON)}
    check(sum(y.values()) == 3 * y[0], "hexagon mass")
    check(phi_divides(y, 2) and phi_divides(y, 3) and not phi_divides(y, 6),
          "hexagon Fourier support")
    r6 = Ring(6)
    two_point = [S for S in (r6.S((0, b)) for b in range(1, 6))]
    check([6] not in two_point and two_point.count([2, 6]) == 1,
          "two-point sets of Z_6 and the order 6")
    # Class-function profiles that satisfy (1.1) for a pair (k, S) failing
    # (T1) or (T2), while no k-subset of Z_N has exactly this S.
    profiles = [
        (6, 2, [6], {1: (3, 4), 2: (1, 4), 3: (0, 1), 6: (1, 1)}),
        (12, 3, [6, 12], {1: (1, 2), 2: (1, 3), 3: (0, 1), 4: (0, 1),
                          6: (1, 3), 12: (1, 1)}),
        (18, 6, [2, 3, 18], {1: (0, 1), 2: (0, 1), 3: (3, 4), 6: (1, 4),
                             9: (0, 1), 18: (1, 1)}),
    ]
    for N, k, S, by_class in profiles:
        check(all(p >= 0 and q > 0 for p, q in by_class.values()),
              "profile values are nonnegative")
        den = 1
        for _, q in by_class.values():
            den = lcm(den, q)
        y = {}
        for n in range(N):
            p, q = by_class[gcd_(n, N)]
            if p:
                y[n] = p * (den // q)
        check(y[0] == den and sum(y.values()) * k == N * den,
              "profile normalization for N = %d" % N)
        check(all(phi_divides(y, s) for s in divisors(N)
                  if s > 1 and s not in S), "profile support for N = %d" % N)
        t1, t2 = t1_t2(tuple(range(k)), S)
        check(not (t1 and t2), "profile pair satisfies T1 and T2")
        ring = Ring(N)
        check(all(ring.S((0,) + rest) != S
                  for rest in combinations(range(1, N), k - 1)),
              "a %d-subset of Z_%d realizes S = %r" % (k, N, S))
    # Eight points (Section 7 of the README): A below has S = {2, 4, 15} in
    # Z_60 and fails (T1); no fibre cover of product < 8 exists and the
    # hexagon function fails, but a function on 5 Z_60 (a copy of Z_12)
    # with ratio 4 is a certificate.
    r60 = Ring(60)
    A = (0, 1, 3, 6, 9, 11, 36, 42)
    S = r60.S(A)
    check(S == [2, 4, 15] and not t1_t2(A, S)[0],
          "the eight-point set has S = {2, 4, 15} and fails (T1)")
    check(not covers(60, S, 8) and not certifies(hexagon(60), S, 8),
          "no fibre or hexagon certificate for the eight-point set")
    g = {5 * m: w for m, w in enumerate(DODECAGON) if w}
    check(certifies(g, S, 8) and sum(g.values()) == 4 * g[0],
          "the function on 5 Z_60 certifies the eight-point set")
    mutated = dict(g)
    mutated[20] = 1
    check(not certifies(mutated, S, 8), "a mutated dodecagon is rejected")

    # Bell's weak tiling of A = {0, 4, 6, 10}: mu = 1 on 8Z, 1/2 on 7, 9, 11
    # mod 12.  Doubled, it is an integer weight of period 24.
    A = (0, 4, 6, 10)
    mu = [2 if n % 8 == 0 else (1 if n % 12 in (7, 9, 11) else 0)
          for n in range(24)]
    check(all(sum(mu[(n - a) % 24] for a in A) == 2 for n in range(24)),
          "Bell's weak tiling")
    ring = Ring(24)
    S = ring.S(A)
    check(classify(ring, A, S)[0] == "tile", "Bell's set tiles")
    # A cover with product equal to |A| must not certify: (0, 1, 2) tiles Z_3.
    check(not certifies(autocorrelation(3, fibre_set(3, [(3, 1)])), [3], 3),
          "cover of product |A| accepted")
    # Mutated hexagon weights lose the Fourier condition.
    bad = {h: w for h, w in enumerate((4, 3, 1, 1, 1, 3))}
    check(not (phi_divides(bad, 2) and phi_divides(bad, 3)),
          "mutated hexagon accepted")
    # The hexagon certificate depends on the whole of S: it passes for
    # S = {3, 4} in Z_12 and fails once an order with gcd(xi, 6) = 1 or
    # 6 | xi is present, as for the tile Z_6 with S = {2, 3, 6}.
    r12 = Ring(12)
    A = (0, 1, 2, 3, 5, 7)
    check(r12.S(A) == [3, 4] and certifies(hexagon(12), [3, 4], 6),
          "hexagon certificate for (0, 1, 2, 3, 5, 7) mod 12")
    r6 = Ring(6)
    full = tuple(range(6))
    S = r6.S(full)
    check(S == [2, 3, 6] and not certifies(hexagon(6), S, 6) and
          classify(r6, full, S)[0] == "tile", "Z_6 tiles")
    t1, t2 = t1_t2(full, [2, 3])
    check(t1 and not t2, "T2 detects a missing order 6")
    # The (R5:R3) set of Z_30 is not a weak tile; a fibre cover certifies it.
    A = (0, 1, 7, 13, 19, 20)
    S = R30.S(A)
    check(S == [30], "S of the (R5:R3) set")
    kind, levels = classify(R30, A, S)
    check(kind == "cover" and levels == [(2, 1)], "cover of the (R5:R3) set")


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    pmax = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    if nmax < 30 or pmax < 8:
        raise CheckFailed("NMAX >= 30 and PMAX >= 8 are needed to exercise "
                          "the hexagon certificate and the (R5:R3) sets")

    classes = minimal_vanishing_30(7)
    # The six classes of Section 4 of the README, each written as its
    # rotation that starts with 0 and is lexicographically least.
    def canon(template):
        return min(tuple(sorted((x + c) % 30 for x in template))
                   for c in range(30))

    r53 = (5, 6, 12, 18, 24, 25)
    z1 = (0, 1, 2, 12, 13, 19, 20)
    z2 = (0, 1, 7, 11, 17, 18, 24)
    expected = {
        canon((0, 15)): 2,
        canon((0, 10, 20)): 3,
        canon((0, 6, 12, 18, 24)): 5,
        canon(r53): 6,
        canon(z1): 7,
        canon(z2): 7,
    }
    check(classes == expected,
          "minimal vanishing sums of weight <= 7: %r" % classes)
    check(shadow(r53, 2) == (4, 2) and shadow(r53, 3) == (4, 1, 1) and
          shadow(r53, 5) == (2, 1, 1, 1, 1), "class sizes of (R5:R3)")
    for t in (z1, z2):
        check(shadow(t, 2) == (4, 3) and shadow(t, 3) == (3, 2, 2) and
              shadow(t, 5) == (2, 2, 1, 1, 1), "class sizes of %r" % (t,))

    controls()

    counts = census(nmax)
    for k in range(2, 8):
        check(counts.get((k, "tile"), 0) > 0, "no tiles of size %d" % k)
    check(counts.get((6, "hexagon"), 0) > 0,
          "the hexagon certificate was never needed")
    check(counts.get((7, "cover"), 0) > 0 and counts.get((7, "tile"), 0) > 0,
          "sets of size 7 were not exercised")
    pp = prime_power_census(pmax)

    summary = ", ".join("k=%d: %d tiles, %d fibre, %d hexagon, %d collisions"
                        % (k, counts.get((k, "tile"), 0),
                           counts.get((k, "cover"), 0),
                           counts.get((k, "hexagon"), 0),
                           counts.get((k, "collision"), 0))
                        for k in range(2, 8))
    ppsum = ", ".join("Z_%d: %d tiles, %d certificates"
                      % (N, pp.get((N, "tile"), 0), pp.get((N, "cover"), 0))
                      for N in sorted({N for N, _ in pp}))
    print("passed %d checks" % CHECKS[0])
    print("all A in Z_N with 0 in A and 2 <= |A| <= 7, N <= %d: %s"
          % (nmax, summary))
    print("prime-power groups up to %d: %s" % (pmax, ppsum))


if __name__ == "__main__":
    main()
