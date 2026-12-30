"""Algebra, distortion, scale, and quantifier checks for event variation.

Standard library only. These tests do not verify the analytic or geometric
inputs or claim anything about a generic large-data evolution.
"""
from fractions import Fraction as Q
from math import comb, factorial, log, exp
from random import Random
from itertools import product


def scales():
    # Test every pairing with the two possible choices of radius.
    count = 0
    for m in range(1, 28):
        for a in range(1, m+1):
            b = m+1-a
            for L in (Q(1), Q(1, 3), Q(1, 10), Q(1, 217)):
                for coefficient in (Q(0), Q(1, 240), Q(1)):
                    q = coefficient/L
                    for factor in (Q(1, 20), Q(1, 2), Q(1), Q(5)):
                        scale = L*factor
                        G = q/scale**(m+1)
                        r = min(L, scale)
                        x = min((q+G*r**(m+1))/r**a, L**b*G)
                        y = min((q+G*r**(m+1))/r**b, L**a*G)
                        assert x*y <= 4*q*G
                        count += 1
    return count


def iteration():
    count = 0
    for l in range(2, 130):
        d = lambda i: 0 if i == 0 else 2**i
        assert max(1, d(l-2))+d(l-1) <= d(l)
        for i in range(2, l):
            for j in range(i):
                # r^i L^(j-i+1) / r^(j+1) = (r/L)^(i-j-1).
                assert i-j-1 >= 0 and d(i-1) <= d(l-2)
                count += 1
    return count


def ordered_products():
    # Integrate a constant velocity on each of three successive legs.
    # The coefficient of the commutative monomial x^i y^j z^k is the
    # sum over all orders of those three velocity components.
    rng = Random(624187)
    count = 0
    for _ in range(35):
        vectors = [tuple(rng.randint(-5, 5) for _ in range(3))
                   for _ in range(3)]
        shifts = tuple(map(sum, zip(*vectors)))
        parts = {}
        for a, b, c in product(range(5), repeat=3):
            if a+b+c > 4:
                continue
            parts[a, b, c] = 0
        coeffs = dict(parts)
        coeffs[0, 0, 0] = 1
        for v in vectors:
            new = dict(parts)
            for p, value in coeffs.items():
                for r in parts:
                    idx = tuple(x+y for x, y in zip(p, r))
                    if idx in new:
                        z = value
                        for x, j in zip(v, r):
                            z *= Q(x**j, factorial(j))
                        new[idx] += z
            coeffs = new
        for idx, val in coeffs.items():
            expected = 1
            for x, j in zip(shifts, idx):
                expected *= Q(x**j, factorial(j))
            assert expected == val
            count += 1
    return count


def shifted_moments():
    # Product bump moments split into 1D Gram matrices. Use the exact
    # unit interval model, after rescaling, with a polynomial weight.
    count = 0
    def moment(i):
        return Q(0) if i % 2 else Q(4, (i+1)*(i+3))
    for n in range(1, 10):
        for shift in (Q(-8), Q(-2, 3), Q(0), Q(3, 7), Q(7)):
            # Moments of the shifted monomials; a triangular change.
            a = [[sum(comb(j,k)*shift**(j-k)*moment(i+k)
                      for k in range(j+1))
                  for j in range(n)] for i in range(n)]
            for k in range(n):
                assert a[k][k] > 0
                for i in range(k+1, n):
                    r = a[i][k]/a[k][k]
                    for j in range(k, n):
                        a[i][j] -= r*a[k][j]
                count += 1
    return count


def exceptional():
    rng = Random(186119)
    count = 0
    for n in (6, 97, 527, 3271):
        q = [rng.randrange(0, 15) if rng.random() < 0.07 else 0
             for _ in range(n)]
        total = sum(q)
        for delta in (1, 4, 27, 219, 1999):
            for kap in (4, 37, 100, 10000):
                windows = [sum(q[i:i+delta]) for i in range(n)]
                assert sum(windows) <= total*delta
                bad = sum(i+delta >= n or q[i]*delta > kap or windows[i] > kap
                          for i in range(n))
                assert bad*kap <= delta*(kap+2*total)
                count += n
    return count


def frames():
    # Flat examples give equality at zero optimized variation. Test
    # velocity changes under boosts of rapidity at most M.
    rng = Random(98712)
    count = 0
    for j in range(1, 5000):
        M = rng.uniform(0., 6.)
        a = rng.uniform(-M, M)
        b = rng.uniform(-1., 1.)
        ratio = (exp(a)*(1-b)+exp(-a)*(1+b))/2
        assert exp(-M)-1e-12 <= ratio <= exp(M)+1e-12
        # Backward span of a ray launched in a Kasner direction.
        u = exp(-rng.uniform(.1, 16.))
        p = rng.choice((-1/3, 2/3))
        T = 1-u
        lam = (1-u**(p+1))/(p+1)
        rad = (1-u**(1-p))/(1-p)
        m = -4*log(u)/3
        assert exp(-m)*T <= lam <= exp(m)*T
        assert exp(-m)*T <= rad <= exp(m)*T
        count += 3
    return count


def endpoint_gaps():
    # LSC duration sigma(0)=1, sigma(x)=2 for x>0. An upper
    # semicontinuous cost must also have the prescribed boundary blowup
    # to force a gap uniform at zero. Compare a cost missing that input.
    count = 0
    for n in range(2, 65):
        x = Q(1, n)
        s = 1-x
        intrinsic = s/(2-s)
        guarded = max(intrinsic, s/(max(1-s,0)+x))
        assert intrinsic <= 1 and guarded == Q(n-1, 2)
        count += 1
    return count


if __name__ == "__main__":
    values = [f() for f in (scales, iteration, ordered_products, shifted_moments,
                            exceptional, frames, endpoint_gaps)]
    print("Event variation cases", values, "total", sum(values))
