"""Exact arithmetic tests for the mirror sextic fourfold. Standard library only.

Count open-torus points on the quotient by a meet-in-the-middle sum.
For the mixed orthogonal sign see the proof in Mirrors.md. The determinant
is also checked from point counts in degree three for the smallest example.
The calculation is for the rank-five summand, not a count on a resolution.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import isqrt, prod


def check(ok, *info):
    if not ok:
        raise ValueError("check failed: " + " ".join(map(str, info)))


def chi(a, p):
    return (pow(a, (p - 1) // 2, p) + 1) % p - 1


def square(a):
    a = F(a)
    return (a >= 0 and isqrt(a.numerator)**2 == a.numerator
            and isqrt(a.denominator)**2 == a.denominator)


def field(p, e):
    """F_p[u]/f, coded by base-p digits from the constant term up."""
    check(3 < p and all(p % a for a in range(2, isqrt(p) + 1)), p)
    check(1 <= e <= 3, e)
    q = p**e
    # In degrees 2 or 3, absence of a root is equivalent to irreducibility.
    f = (0,) if e == 1 else next(
        c for c in product(range(p), repeat=e)
        if all((x**e + sum(a*x**i for i, a in enumerate(c))) % p
               for x in range(p)))
    digits = [tuple(x // p**i % p for i in range(e)) for x in range(q)]

    def code(z):
        return sum((z[i] % p) * p**i for i in range(e))

    def times(x, y):
        z = [0] * (2*e - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[i+j] += a*b
        for i in range(2*e-2, e-1, -1):
            for j in range(e):
                z[i-e+j] -= z[i]*f[j]
        return code(z)

    add = [[code([a+b for a, b in zip(x, y)]) for y in digits] for x in digits]
    mul = [[times(x, y) for y in digits] for x in digits]
    neg = [row.index(0) for row in add]
    inv = [0] + [row.index(1) for row in mul[1:]]
    check(all(len(set(row)) == q for row in mul[1:]), p, e)
    return add, mul, neg, inv


def counts(p, e, ts):
    """Count six nonzero ordered entries of product 1 and sum 6t."""
    q = p**e
    add, mul, neg, inv = field(p, e)
    hist = [[0]*q for _ in range(q)]
    for a, b, c in combinations_with_replacement(range(1, q), 3):
        mult = 1 if a == c else 3 if a == b or b == c else 6
        hist[add[add[a][b]][c]][mul[mul[a][b]][c]] += mult
    check(sum(map(sum, hist)) == (q - 1)**3)
    out = {}
    for t in ts:
        target = 6*t % p
        u = sum(row[v]*hist[add[target][neg[s]]][inv[v]]
                for s, row in enumerate(hist) for v in range(1, q))
        if e == 1:
            # Independent enumeration of the fifth free entry and its companions.
            brute = sum((sum(a) + pow(prod(a), -1, p) - target) % p == 0
                        for a in product(range(1, p), repeat=5))
            check(brute == u, p, t, u, brute)
        # Complement subtracted from the hyperplane at infinity, then Tate twist.
        h = ((q - 1)**5 + 1) // q
        out[t] = (u, F(u - h, q*q))
    return out


def split_test(a, b):
    """Sufficient exact certificate for independence modulo roots of unity.

    y1,y2 have polynomial y^2 - a*y + b, y_i = z_i + 1/z_i.
    'pass' certifies two independent flips of the z_i, and nontorsion.
    A failed sufficient test makes no claim of algebraicity or dependence.
    """
    disc = a*a - 4*b
    left, right = 4 + 2*a + b, 4 - 2*a + b
    if disc <= 0 or min(left, right) <= 0 or abs(a) >= 4:
        return 'collision'
    if square(disc):
        root = F(isqrt(disc.numerator), isqrt(disc.denominator))
        if any(((a+s*root)/2).denominator == 1 for s in (-1, 1)):
            return 'extra-torsion'
    elif a.denominator == b.denominator == 1:
        return 'extra-torsion'
    if square(left*right) or square(left*right/disc):
        return 'flip-inconclusive'
    return 'pass'


def certificates(p, third=False):
    ts = [t for t in range(p) if pow(t, 6, p) != 1]
    c1, c2 = (counts(p, e, ts) for e in (1, 2))
    if third:
        c3 = counts(p, 3, ts)
    result = {}
    for t in ts:
        u1, tr = c1[t]
        u2, tr2 = c2[t]
        delta = chi(t**6-1, p)
        e2 = (tr*tr - tr2)/2
        a = tr - delta
        b = e2 - delta*a - 2
        check((tr*p**2).denominator == (e2*p**4).denominator == 1)
        # Orthogonal reciprocity gives e3 = delta * e2.
        if third:
            u3, tr3 = c3[t]
            e3 = (tr3 - tr*tr2 + e2*tr)/3
            check(e3 == delta*e2, p, t, e3, delta, e2)
            print(f"third p={p} t={t} U3={u3} tr3={tr3} e3={e3}")
        status = split_test(a, b)
        result[t] = (u1, u2, delta, a, b, status)
        print(f"{p:2} {t:2} {u1:7} {u2:13} {delta:2} {str(a):>10} "
              f"{str(b):>12} {status}")
    for t in ts:
        check(result[t] == result[(-t) % p], "sign symmetry", p, t)
    return result


if __name__ == '__main__':
    print(" p  t      U1            U2  d          a            b flip-test")
    for prime in (5, 11, 13):
        cases = certificates(prime, prime == 5)
        passed = {t for t, rec in cases.items() if rec[-1] == 'pass'}
        expected = {5: {2, 3}, 11: {3, 4, 5, 6, 7, 8}, 13: set()}
        check(passed == expected[prime], prime, passed)
        if prime == 5:
            check(cases[2] == (171, 318291, -1, F(-9, 25), F(-158, 125), 'pass'))
            check(pow(133, -1, 5) == 2)
            for p in (7, 19):
                check(133 % p == 0)
            for p in (11, 67):
                check((133**6-1) % p == 0 and (133**6-1) % (p*p) != 0)
    print("Confirmed t=1/133 at poles 7,19 and simple contacts 11,67.")
    print("Confirmed the F5, F11 and F13 certificate lists.")
