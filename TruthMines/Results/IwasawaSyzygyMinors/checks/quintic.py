"""Independent integer certificate for the degree-135 example.

This checks the defining polynomial, small ideals, units, local
independence and all six ordered splitting tests. Standard library.
"""
from fractions import Fraction
from itertools import product
from math import isqrt

if not __debug__:
    raise RuntimeError("Use assertions")

F = (-1, 3, 1, -5, 0, 1)
UNITS = ((-3, -1, 5, 0, -1), (-2, 0, 5, 0, -1),
         (-2, -1, 5, 0, -1), (-1, 4, 0, -1, 0))
RAY = ((42727, 26038, (14, -3, -10, 1, 2)),
       (57427, 30622, (0, 8, -2, 1, 1)),
       (103549, 69313, (8, 10, 12, -3, -3)))
ONE = (1, 0, 0, 0, 0)


def evaluate(f, x):
    return sum(v*x**i for i, v in enumerate(f))


def prime(p):
    assert p > 1 and all(p % i != 0 for i in range(2, isqrt(p)+1))


def multiply(a, b, modulus=0):
    out = [0]*9
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    for j in reversed(range(4)):
        top = out[j+5]
        for k, c in enumerate(F):
            out[j+k] -= top*c
    assert not any(out[5:])
    return tuple(x % modulus if modulus else x for x in out[:5])


def power(a, n, modulus):
    out = ONE
    while n:
        if n & 1:
            out = multiply(out, a, modulus)
        a = multiply(a, a, modulus)
        n //= 2
    return out


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i*x*determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]) if x)


def norm(a):
    return determinant([multiply(a, ONE[-j:]+ONE[:-j]) for j in range(5)])


def small_primes():
    """Five-dimensional power basis, integer arithmetic only."""
    for p in (61, 397):
        prime(p)
    assert norm(tuple(i*F[i] for i in range(1, 6))) == 61*397 == 24217
    points = [-3, -2, 0, Fraction(1, 2), 1, 2]
    assert all(evaluate(F, a)*evaluate(F, b) < 0 for a, b in zip(points, points[1:]))
    for p in (2, 3):
        assert all(evaluate(F, a) % p for a in range(p))
        # A reducible quintic without a linear factor has a quadratic factor.
        for a, b in product(range(p), repeat=2):
            f = list(F)
            while len(f) > 2:
                c = f.pop()
                f[-1] -= c*b
                f[-2] -= c*a
            assert any(t % p for t in f)
    assert 120**2*24217 < (6*5**5)**2
    assert [a for a in range(5) if evaluate(F, a) % 5 == 0] == [3]
    gen = (-3, 2, 9, -1, -2)
    assert abs(norm(gen)) == 5 and evaluate(gen, 3) % 5 == 0
    print("five real, irreducible mod 2 and 3, discriminant 61*397, prime of norm 5")


def independent_units():
    columns = []
    for u in UNITS:
        assert abs(norm(u)) == 1
        a = power(u, 242, 9)
        v = tuple((x-y) % 9 for x, y in zip(a, ONE))
        assert all(x % 3 == 0 for x in v)
        columns.append(tuple(x//3 for x in v))
    rows = list(zip(*columns))
    print("local columns, shown by rows", rows)
    assert rows == [(2, 1, 1, 1), (0, 0, 1, 1), (0, 2, 1, 2),
                    (0, 0, 2, 1), (1, 1, 0, 1)]
    for coeff in product(range(3), repeat=4):
        if any(coeff):
            assert any(sum(x*y for x, y in zip(row, coeff)) % 3 for row in rows)


def splitting():
    assert len({p for p, _, _ in RAY}) == len(RAY)
    for p, z, g in RAY:
        prime(p)
        assert p % 9 in (4, 7)
        assert 24217 % p and evaluate(F, z) % p == 0
        assert norm(g) == p and evaluate(g, z) % p == 0
        tests = list(UNITS)+[h for q, _, h in RAY if q != p]
        residues = [pow(evaluate(h, z), (p-1)//3, p) for h in tests]
        assert residues == [1]*6
        print(p, "root", z, "norm", norm(g), "unit and splitting tests", residues)


if __name__ == "__main__":
    small_primes()
    independent_units()
    splitting()
