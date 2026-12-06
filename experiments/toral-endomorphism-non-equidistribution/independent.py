#!/usr/bin/env python3
"""Finite-model verifier: orbit visits of integer unipotent maps on (Z/q)^d.

Authorship: clean-room.  Written from the task specification alone; no
manuscript and no other implementation was consulted.  Standard library only,
no arguments and no assert statements, so every check also runs under
`python -E -B -O`.  Exit status 0 means every check passed; otherwise the
first failed check is reported and the exit status is 1.

Claim.  Let U = I + N, N an integer nilpotent matrix, act on (Z/q)^d.  For a
cyclic U-orbit outside ker N let j be the largest index with N^j x != 0 mod q.
Then the penultimate differences N^(j-1) U^n x form an arithmetic progression
in n whose step N^j x has a nonzero coordinate, and if the orbit meets the
open cube max_i ||x_i/q|| < r, its visit fraction is at most (2A + B) r with
A = |N^(j-1)|, B = |N^j| (integer row-sum norms).  For r in (t/q, (t+1)/q]
that cube is {x : max_i dist(x_i, 0) <= t}, so testing
    hits * q <= (2A + B) * t * period    for every integer t >= 0
covers every real r > 0.
"""
import sys
import time
from collections import Counter
from fractions import Fraction
from itertools import count, product
from math import factorial, gcd

SHEAR = ((0, 1), (0, 0))
JORDAN3 = ((0, 1, 0), (0, 0, 1), (0, 0, 0))
SKEW3 = ((-1, 1, 0), (-1, 0, 1), (-1, 0, 1))  # a non-triangular conjugate of JORDAN3
MIXED3 = ((0, 2, -1), (0, 0, 3), (0, 0, 0))
TWO_SHEARS = ((0, 1, 0, 0), (0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 0))

# (name, N, q, centre).  The last four centre the cube at a periodic point c
# and pass to the power V = U^p (p the period of c), which fixes c.
CASES = [
    ("shear", SHEAR, 12, (0, 0)), ("shear", SHEAR, 25, (0, 0)),
    ("jordan3", JORDAN3, 9, (0, 0, 0)), ("jordan3", JORDAN3, 10, (0, 0, 0)),
    ("skew3", SKEW3, 8, (0, 0, 0)), ("mixed3", MIXED3, 12, (0, 0, 0)),
    ("two-shears", TWO_SHEARS, 6, (0, 0, 0, 0)),
    ("shear", SHEAR, 12, (5, 6)), ("shear", SHEAR, 25, (3, 5)),
    ("jordan3", JORDAN3, 10, (0, 5, 0)), ("two-shears", TWO_SHEARS, 6, (1, 3, 2, 0)),
]


def check(ok, what):
    if not ok:
        sys.exit("FAIL: " + what)


def identity(d):
    return tuple(tuple(int(i == k) for k in range(d)) for i in range(d))


def shift(m, s):  # m + s I
    return tuple(tuple(v + s * (i == k) for k, v in enumerate(row)) for i, row in enumerate(m))


def mul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def mod(a, q):
    return tuple(tuple(v % q for v in row) for row in a)


def power(m, e, q=0):
    """m^e by repeated squaring; reduced mod q when q > 0."""
    red = (lambda a: mod(a, q)) if q else (lambda a: a)
    out, m = identity(len(m)), red(m)
    while e:
        if e & 1:
            out = red(mul(out, m))
        m, e = red(mul(m, m)), e >> 1
    return out


def det2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def order(m, q):  # least k >= 1 with m^k = I mod q; m must be invertible mod q
    k, p = 1, mod(m, q)
    while p != identity(len(m)):
        k, p = k + 1, mod(mul(p, m), q)
    return k


def act(m, x, q):
    return tuple(sum(c * v for c, v in zip(row, x)) % q for row in m)


def sub(x, y, q):
    return tuple((a - b) % q for a, b in zip(x, y))


def norm(m):  # row-sum norm: the operator norm for the sup norm
    return max(sum(map(abs, row)) for row in m)


def dist(v, q):  # q * ||v/q||
    v %= q
    return min(v, q - v)


def orbit(V, x, q):
    pts, y = [x], act(V, x, q)
    while y != x:
        pts.append(y)
        y = act(V, y, q)
    return pts


def measure(points):  # orbit distribution, as (point, mass) pairs
    return tuple(sorted(Counter(points).items()))


def pushforward(mu, a, q):  # image of mu under x -> a x
    out = Counter()
    for pt, w in mu:
        out[tuple(a * v % q for v in pt)] += w
    return tuple(sorted(out.items()))


def first_return(mu, a, q):
    """Least k >= 1 with (x -> a^k x)_* mu = mu, or None.  The pushforwards lie
    in a finite set, so stopping at the first repeated one is exhaustive."""
    seen, nu = set(), mu
    for k in count(1):
        nu = pushforward(nu, a, q)
        if nu == mu:
            return k
        if nu in seen:
            return None
        seen.add(nu)


def verify_orbit(ws, P, j, q, stats):
    """ws lists one cyclic orbit w_n = V^n w_0 of V = I + M; P[k] = M^k over Z."""
    p = len(ws)
    step = act(P[j], ws[0], q)
    i = next(k for k, s in enumerate(step) if s)  # fixed nonzero coordinate of M^j w_0
    diffs = ws
    for _ in range(j - 1):  # literal differences along the orbit
        diffs = [sub(diffs[(n + 1) % p], diffs[n], q) for n in range(p)]
    for n, w in enumerate(ws):
        check(diffs[n] == act(P[j - 1], w, q), "penultimate difference = M^(j-1) V^n w_0")
        check(diffs[n] == tuple((a + n * s) % q for a, s in zip(diffs[0], step)),
              "penultimate differences form an arithmetic progression")
    check(p % (q // gcd(step[i], q)) == 0, "progression period divides the orbit period")
    stats["progression points"] += p
    K = 2 * norm(P[j - 1]) + norm(P[j])
    hist = Counter(max(dist(v, q) for v in w) for w in ws)
    hits = 0
    for t in range(q // 2 + 1):
        hits += hist[t]
        if hits:  # the orbit meets the open cube of every radius r in (t/q, (t+1)/q]
            check(hits * q <= K * t * p, "visit fraction <= (2|M^(j-1)| + |M^j|) r")
            stats["cube checks"] += 1
            stats["cube checks with bound < 1"] += int(K * t < q)
            stats["largest visit/bound"] = max(stats["largest visit/bound"],
                                               Fraction(hits * q, K * t * p))


def verify_model(N, q, centre):
    d, stats, seen = len(N), Counter(), set()
    zero = tuple((0,) * d for _ in range(d))
    check(power(N, d) == zero, "N is nilpotent over Z")
    U = shift(N, 1)
    period = len(orbit(U, centre, q))
    M = shift(power(U, period), -1)  # V = U^period = I + M
    V = shift(M, 1)
    check(power(M, d) == zero and act(V, centre, q) == centre,
          "V is integer unipotent and fixes the centre")
    for x in product(range(q), repeat=d):
        if x in seen:
            continue
        orb = orbit(V, x, q)
        seen.update(orb)
        ws = [sub(y, centre, q) for y in orb]  # V^n (x - c) = V^n x - c
        P = [identity(d)]
        while any(act(P[-1], ws[0], q)):
            P.append(mul(P[-1], M))
        j = len(P) - 2  # largest j with M^j (x - c) != 0 mod q
        stats["orbits"] += 1
        if j >= 1:
            verify_orbit(ws, P, j, q, stats)
        else:
            stats["orbits inside ker"] += 1
    check(stats["cube checks with bound < 1"] > 0, "the bound is tested where it is below 1")
    return period, stats


def shear_control():
    """Shear negative control, q = 9.  If x2 != 0 but 3 x2 = 0 mod 9, multiplying
    by the prime 3 kills the transverse coordinate x2: the uniform distribution
    on the U-orbit of x goes to a point mass on ker N and never returns under
    powers of 3, while the unit 2 brings it back.  A point mass at 0 also breaks
    the visit bound of x's level j = 1, so 'outside ker N' cannot be dropped."""
    q, ell, unit = 9, 3, 2
    U, stats = shift(SHEAR, 1), Counter()
    level_one = 2 * norm(identity(2)) + norm(SHEAR)
    dists = {measure(orbit(U, x, q)) for x in product(range(q), repeat=2)
             if x[1] and ell * x[1] % q == 0}
    for mu in sorted(dists):
        image = pushforward(mu, ell, q)
        check(len(mu) > 1 and len(image) == 1, "multiplication by ell collapses the distribution")
        y = image[0][0]
        check(y[1] == 0 and act(SHEAR, y, q) == (0, 0), "the image lies in ker N")
        check(first_return(mu, ell, q) is None, "no power of ell returns the distribution")
        stats["never return under 3"] += 1
        check(first_return(mu, unit, q) is not None, "some power of the unit 2 returns it")
        stats["return under 2"] += 1
        orb = orbit(U, y, q)
        hits = sum(max(dist(v, q) for v in z) <= 1 for z in orb)
        if hits:  # level-1 bound at t = 1 would be level_one / q
            check(hits * q > level_one * 1 * len(orb), "the kernel image breaks the level-1 bound")
            stats["kernel images breaking the bound"] += 1
    check(stats["kernel images breaking the bound"] > 0, "the negative control is not vacuous")
    return stats


def factorial_returns():
    """A^(n!) = B^(n!) = I mod q for all large n when q is coprime to det A and
    det B (both are then elements of the finite group GL_2(Z/q)); a prime shared
    by q and det A blocks every return of A."""
    A, B = ((2, 1), (0, 1)), ((1, 0), (1, 3))  # det 2 and det 3
    I, ns = identity(2), range(1, 13)
    check(A != B and mul(A, B) != mul(B, A), "A and B are distinct and do not commute")

    q = 35
    check(gcd(det2(A), q) == 1 and gcd(det2(B), q) == 1, "q is coprime to both determinants")
    a, b = order(A, q), order(B, q)
    lcm = a * b // gcd(a, b)
    both = [n for n in ns if all(power(m, factorial(n), q) == I for m in (A, B))]
    check(bool(both) and both == [n for n in ns if factorial(n) % lcm == 0],
          "simultaneous returns at n!, exactly when lcm of the orders divides n!")

    bad = 70
    g = gcd(det2(A), bad)
    check(g > 1 and gcd(det2(B), bad) == 1, "only det A shares a prime with the denominator")
    for n in ns:
        An = power(A, factorial(n), bad)
        # g | det(A)^k = det(A^k) for every k >= 1, while det(I) = 1: A never returns
        check(An != I and det2(An) % g == 0, "A does not return without coprimality")
    b_only = [n for n in ns if power(B, factorial(n), bad) == I]
    check(bool(b_only), "B, coprime to the same denominator, still returns")
    return q, (a, b), both, bad, g, b_only


def main():
    start = time.perf_counter()
    print("authorship: clean-room (written from the specification alone)")
    for name, N, q, centre in CASES:
        period, s = verify_model(N, q, centre)
        check(period > 1 or not any(centre), "a translated centre uses a genuine power of U")
        print(f"{name} q={q} centre={centre} V=U^{period}: {s['orbits']} orbits, "
              f"{s['orbits inside ker']} inside ker, {s['progression points']} progression points, "
              f"{s['cube checks']} cube checks ({s['cube checks with bound < 1']} with bound < 1), "
              f"largest visit/bound {s['largest visit/bound']}")
    s = shear_control()
    print(f"shear control q=9: {s['never return under 3']} orbit distributions collapse onto "
          f"ker N under x3 and never return; {s['return under 2']} return under x2; "
          f"{s['kernel images breaking the bound']} kernel images break the level-1 bound")
    q, orders, both, bad, g, b_only = factorial_returns()
    print(f"factorial returns mod {q}: orders {orders}, A^(n!) = B^(n!) = I for n in {both}; "
          f"mod {bad} (gcd(det A, {bad}) = {g}): A^(n!) != I for every n, "
          f"B^(n!) = I for n in {b_only}")
    print(f"all checks passed in {time.perf_counter() - start:.2f} s")


if __name__ == "__main__":
    main()
