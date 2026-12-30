"""Finite tests of determinant and denominator identities. Standard library only."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt


def check(ok):
    if not ok:
        raise ArithmeticError("consistency check failed")


def det(rows):
    # Fraction-free elimination over Z.
    a = [r[:] for r in rows]
    old, sign = 1, 1
    n = len(a)
    for j in range(n - 1):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            return 0
        if p != j:
            a[j], a[p] = a[p], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, n):
            for r in range(j + 1, n):
                v = pivot * a[i][r] - a[i][j] * a[j][r]
                a[i][r], rem = divmod(v, old)
                check(rem == 0)
        old = pivot
    return sign * a[-1][-1]


def exceptional(k, t):
    return [[-int(i+j >= k+1) - t*int(i+j >= k) for i in range(1, k+1)]
            for j in range(1, k+1)]


def delta(k):
    return (-1)**(1 + (k-1)*(k-2)//2)


def pair(k, x, y, z):
    # Original form diag(1,-1,eps) with W spanned by the first two.
    # z is a vector whose pairing is the restriction to the center.
    eps = (-1)**k
    diag = [1, -1, eps]
    r = 3 + 2*k
    m = [[0]*r for _ in range(r)]
    for i in range(3):
        m[i][i] = diag[i]
    for b, t in enumerate((x, y)):
        shift = 3 + k*b
        for j, row in enumerate(exceptional(k, t)):
            m[shift+j][shift:shift+k] = row
        for j in range(3):
            m[shift+k-1][j] = m[j][shift+k-1] = diag[j]*z[j]*t
    for l in (2, 3):
        ind = list(range(l)) + list(range(3, r))
        sub = [[m[i][j] for i in ind] for j in ind]
        b = eps * sum(d*v*v for d, v in zip(diag, z[:l]))
        pred = (1+x)*(1+y) - b * (x**(k+1)*(1+y) + y**(k+1)*(1+x))
        check(det(sub) == (-1 if l == 2 else -eps) * pred)


def matrices():
    n, s = 0, 0
    for k in range(2, 20):
        for t in range(-7, 9):
            c = exceptional(k, t)
            check(det(c) == delta(k)*(1+t))
            check(det([r[:-1] for r in c[:-1]]) == delta(k)*(-1)**k*t**(k-1))
            n += 1
    for k in range(2, 10):
        for x, y in product(range(-3, 4), repeat=2):
            for z in ((2, 3, 1), (1, 1, 2), (0, 2, 0), (0, 0, 1)):
                pair(k, x, y, z)
                s += 2
    print(n, "exceptional matrices and", s, "two-center determinants OK")


def primes(maxp):
    return [p for p in range(2, maxp+1) if all(p % i for i in range(2, isqrt(p)+1))]


def curves():
    trials, missing, large = 0, 0, 0
    for p in primes(443) + [1009, 2027, 5003]:
        inv = [pow(t, -1, p) for t in range(1, p)]
        for n in range(3, min(13, p)):
            freq = [0]*p
            for t in range(p-1):
                freq[(pow(t, n, p)*inv[t]) % p] += 1
            vals = range(1, p) if p < 500 else [1, 2, p-1, n, p//3]
            for a in vals:
                ct = sum(freq[j] * freq[(a-j) % p] for j in range(p))
                dev = max(0, abs(ct-p-1) - n - 6)
                check(dev*dev <= (n*(n-1))**2 * p)
                if (p - n - 5) > 0 and (p - n - 5)**2 > (n*(n-1))**2 * p:
                    check(ct > 0)
                    large += 1
                missing += int(ct == 0)
                trials += 1
    print(trials, "finite curve counts,", large, "positive by bound,",
          missing, "empty cases below threshold")


def denominators():
    n = 0
    for k, r, b, c in product(range(2, 11), (1, 2, 5, 11), (-3, 0, 2), (1, 4)):
        for m in list(range(2, 101)) + [1001, 1234567]:
            a = 9
            x, y = a*(m+1), m+2
            d = x**k * (x+y) - b*y**(k+1)
            h = x**k * (x+y) - (b+c)*y**(k+1)
            f = Fraction(x**r * h, d)
            check(gcd(x, y) == gcd(y, a))
            # Common divisors of d and h divide c*y^(k+1).
            # With d ≡ x^(k+1) mod y they divide c*a^((k+1)^2).
            bound = c*a**((k+1)**2)
            check(bound % gcd(d, h) == 0)
            if b:
                check((abs(b)*a**(k+1)) % gcd(x, d) == 0)
                bound *= (abs(b)*a**(k+1))**r
                rem = d
            else:
                rem = d // x**min(r, k)
                bound *= a**max(0, r-k)
            check(rem % f.denominator == 0 and bound % (rem//f.denominator) == 0)
            n += 1
    print(n, "evaluated cancellations OK")


def collision_sums():
    # Every exponent residue occurs, including exponents divisible by p-1.
    ni = 0
    nd = 0
    for p in primes(149)[1:]:
        for n in range(1, p):
            vals = [pow(t, n, p)*pow(t+1, -1, p) % p for t in range(p-1)]
            fibers = {}
            for t, v in enumerate(vals):
                fibers.setdefault(v, []).append(t)
            ratios = set()
            for xs in fibers.values():
                for x in xs:
                    for y in xs:
                        if x != y:
                            u = x*pow(y, -1, p) % p
                            check(u not in ratios and u not in (0, 1))
                            ratios.add(u)
            check(len(ratios) == p - gcd(n, p-1) - gcd(n-1, p-1))
            check(2*len(fibers) >= p+1)
            check(len({(a+b) % p for a in fibers for b in fibers}) == p)
            ni += 1
            if p <= 37:
                # Find the vanishing set of the normalized determinant
                # in the full residue plane, including x=-1 or y=-1.
                zeros = [set() for _ in range(p)]
                xn = [pow(x, n, p) for x in range(p)]
                for x, y in product(range(p), repeat=2):
                    shift = (xn[x]*(1+y) + xn[y]*(1+x)) % p
                    value = (1+x)*(1+y) % p
                    for b in range(p):
                        if (value - b*shift) % p == 0:
                            zeros[b].add((x, y))
                for i in range(p):
                    for j in range(p):
                        check((zeros[i] <= zeros[j]) == (i == j))
                        nd += 1
    print(ni, "collision and sumset tests,", nd, "modular implications OK")


def fivefold():
    matrix = [[4, 0, -6, 0], [0, -6, -6, -1], [-6, -6, 30, 0], [0, -1, 0, 0]]
    for length, d, b in [(3, -648, 27), (4, -84, 21)]:
        m = [r[:length] for r in matrix[:length]]
        check(det(m) == d)
        minor = [[a for j, a in enumerate(row) if j != 2]
                 for i, row in enumerate(m) if i != 2]
        check(det(minor)*b == d)
    tests = 0
    for p in primes(997):
        if p in (2, 3, 7):
            continue
        image = {t**3 * pow(t+1, -1, p) % p: t for t in range(p-1)}
        value = next(v for v in image if (27-v) % p in image)
        x, y = image[value], image[(27-value) % p]
        mat = [r[:] + [0, x*int(i == 2), 0, y*int(i == 2)]
               for i, r in enumerate(matrix)]
        for j, t in enumerate((x, y)):
            for i, row in enumerate(exceptional(2, t)):
                mat.append([0, 0, t*i, 0] + [0]*2*j + row + [0]*2*(1-j))
        ind = [i for i in range(8) if i != 3]
        sub = [[mat[i][j] for j in ind] for i in ind]
        check(det(mat) % p != 0 and det(sub) % p == 0)
        check(any(det([[a for j, a in enumerate(row) if j != t]
                       for i, row in enumerate(sub) if i != t]) % p != 0
                  for t in range(7)))
        tests += 1
    print(tests, "fivefold primes with full rank and restricted corank one OK")


if __name__ == "__main__":
    matrices()
    curves()
    collision_sums()
    denominators()
    fivefold()
