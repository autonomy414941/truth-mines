"""Class number one and 3-adic units for Q(theta, s), s^2 = -2, theta^5 = theta+1.

Each length-10 list is in the product basis with theta exponent varying first.
The elementary integer determinant is shared with the degree-15 certificate.
"""

from itertools import product
from math import factorial
from finite_term import det, prime


# One degree-one prime from each pair interchanged by s -> -s.
# Rows give q, theta mod q, s mod q, coefficients of a generator.
LINEAR = [
    (17, 6, 7, [0, 0, 0, -1, 1, 0, 1, 0, 0, 0]),
    (17, 8, 7, [0, 0, 0, 1, -1, 1, 0, 0, 0, -1]),
    (19, 13, 6, [-1, 0, 0, 0, 0, 1, 0, 0, 0, -1]),
    (41, 8, 11, [1, -1, 0, -1, 0, -1, 0, 0, 0, 1]),
    (41, 26, 11, [1, 0, -1, 0, 0, 0, 1, 0, -1, 0]),
    (43, 9, 16, [-1, 0, 1, 1, -1, 0, -1, -1, 1, 0]),
    (43, 18, 16, [1, 1, 0, -1, 0, -1, 0, 1, 0, 0]),
    (67, 14, 20, [-1, 1, 0, 0, 1, 1, 0, -1, 1, -1]),
    (97, 38, 17, [-2, -1, 1, -1, 1, 1, 0, 0, 0, -1]),
    (107, 7, 31, [0, 0, 0, 0, 1, 0, 0, -1, 1, -1]),
    (107, 65, 31, [1, -1, -1, 1, -1, 0, 1, -1, 0, 0]),
    (113, 37, 26, [-1, 0, 0, -1, 1, -1, 0, 0, 0, 0]),
    (113, 61, 26, [1, 0, 1, 0, 0, 1, 0, -1, 1, -1]),
    (131, 68, 28, [0, 1, 0, -1, 0, 0, -1, 0, -1, 1]),
    (163, 54, 18, [0, -1, 0, 0, 0, 1, 0, 0, 0, -1]),
    (163, 83, 18, [0, 0, 1, -2, 1, 0, 0, 0, 0, 1]),
    (163, 98, 18, [-1, -2, -1, 0, 2, 1, 1, -1, -1, 0]),
    (179, 66, 78, [2, 1, -1, -1, -1, 0, 1, 1, 0, -1]),
    (179, 145, 78, [0, 0, 0, 1, 0, -1, 0, 0, 0, 1]),
    (193, 114, 34, [-3, 0, 0, -2, 2, 0, 1, -1, 1, 0]),
    (193, 161, 34, [0, -1, 0, 0, 0, 0, 0, 0, -1, 1]),
    (193, 169, 34, [1, 1, -2, 0, 0, 0, 1, 0, -1, 0]),
    (227, 112, 15, [1, -1, 0, -1, 0, 0, -1, 0, 0, 0]),
    (227, 127, 15, [1, 2, -1, -1, -1, 0, 0, 1, 0, -1]),
    (227, 183, 15, [0, -1, 0, 1, 0, 1, 0, 0, 0, 0]),
    (241, 238, 38, [1, -2, 0, 0, 0, 0, 0, 0, 1, -1]),
    (251, 170, 91, [-1, 0, 1, -1, 1, 0, 0, 1, 0, 0]),
    (281, 58, 29, [0, 0, -1, 2, -1, -1, 0, 0, 0, 1]),
    (281, 87, 29, [-1, 1, -1, 1, 1, 1, 0, 0, 1, -1]),
    (307, 22, 108, [0, 0, 0, 0, 1, 1, 0, 0, 1, -1]),
    (307, 114, 108, [-1, 1, 0, 0, 0, 0, 0, 0, 1, 0]),
    (307, 277, 108, [-1, -2, -1, 1, 1, 1, 0, -1, -1, 1]),
    (313, 59, 130, [2, -1, 0, 0, 0, 0, 0, 0, 1, 0]),
    (331, 131, 75, [-2, -1, 0, -2, 2, 0, -1, 0, 0, 0]),
    (347, 78, 107, [0, -1, 1, 0, 0, -1, 0, 0, 0, 0]),
    (347, 243, 107, [1, -1, 2, 0, 0, -1, 0, 1, -1, 1]),
    (409, 282, 35, [-1, 1, -1, -1, 1, 1, 0, -1, 1, -1]),
    (409, 403, 35, [-1, -1, 0, 0, 1, -1, 0, 0, 0, 1]),
    (433, 185, 69, [2, 0, 1, 2, -1, -1, 1, 0, 0, 0]),
    (443, 341, 21, [1, -1, 0, 0, 0, 1, 1, -1, 0, -1]),
    (457, 6, 37, [1, 0, 0, 0, -1, -1, 0, 1, 0, 0]),
    (457, 306, 37, [1, -2, -5, 0, 4, 3, 4, -1, -3, -1]),
    (467, 102, 126, [-1, -2, -1, 0, 2, 2, 1, -1, -1, 0]),
    (467, 124, 126, [-2, -1, 0, -1, 2, -1, 0, 0, 0, 0]),
    (467, 129, 126, [2, -1, 0, 1, -2, 0, -1, 1, -1, 0]),
    (491, 201, 94, [-1, -1, 0, 0, 1, 1, 1, -1, 0, 0]),
    (499, 124, 67, [0, 0, -1, 0, 0, 0, 0, -1, 1, -1]),
    (499, 189, 67, [0, -1, 1, 0, 0, 0, 0, -1, 0, 0]),
    (499, 350, 67, [1, 1, 0, 0, 0, 1, 0, -1, 1, -1]),
    (521, 265, 163, [-1, 0, -1, -1, 1, 1, 1, 0, 0, -1]),
    (563, 296, 261, [0, 2, -1, 1, 0, -1, 0, 0, 0, 1]),
    (563, 481, 261, [2, 0, 1, -1, 0, 0, 0, 0, 0, 1]),
    (563, 486, 261, [0, -2, 0, 2, -1, 0, -1, -1, 0, 1]),
    (587, 260, 207, [-1, -2, 2, 2, -2, -1, -2, -1, 1, 2]),
    (593, 128, 260, [-2, 1, 0, -1, 2, -1, -1, 0, -1, 1]),
    (601, 407, 104, [0, 1, 0, -1, 0, 0, 1, 0, 0, -1]),
    (617, 63, 43, [-1, 0, 1, -1, 1, 0, 0, 0, 1, 0]),
    (619, 552, 288, [0, 1, 1, -1, 1, 2, 0, -1, 1, -1]),
]


def mul(u, v):
    a = [[0]*9 for _ in range(2)]
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            e = i//5+j//5
            a[e % 2][i % 5+j % 5] += x*y*(-2 if e == 2 else 1)
    out = []
    for b in a:
        for k in range(8, 4, -1):
            b[k-5] += b[k]
            b[k-4] += b[k]
        out.extend(b[:5])
    return out


def matrix(u):
    return [mul(u, [int(i == j) for i in range(10)]) for j in range(10)]


def rank(a, q):
    a = [list(row) for row in a]
    t = 0
    for j in range(len(a[0])):
        k = next((i for i in range(t, len(a)) if a[i][j] % q), None)
        if k is None:
            continue
        a[t], a[k] = a[k], a[t]
        inv = pow(a[t][j], -1, q)
        for i in range(t+1, len(a)):
            b = (inv*a[i][j]) % q
            a[i] = [(x-b*y) % q for x, y in zip(a[i], a[t])]
        t += 1
    return t


def f(t):
    return t**5-t-1


def value(u, t, z):
    return sum(x*t**(i % 5)*z**(i//5) for i, x in enumerate(u))


def quad_roots(q):
    # Count degree-one and degree-two factors of f by enumerating
    # monic irreducible quadratics. Multiplicities are immaterial.
    lin = sum(f(t) % q == 0 for t in range(q))
    quad = 0
    for a, b in product(range(q), repeat=2):
        if any((x*x+b*x+a) % q == 0 for x in range(q)):
            continue
        c = [-1, -1, 0, 0, 0, 1]
        for j in range(5, 1, -1):
            c[j-1] -= b*c[j]
            c[j-2] -= a*c[j]
        if c[0] % q == c[1] % q == 0:
            quad += 1
    return lin, quad


def ideals():
    # D = -2869^2 * 8^5, pi > 3.14, sqrt(8) < 2.83.
    assert 400**5*factorial(10)*2869*64*283 < 640*314**5*10**10*100
    pairs = {(q, t, z) for q in range(2, 641) if prime(q)
             for t in range(q) if f(t) % q == 0
             for z in range(1, q//2+1) if (z*z+2) % q == 0}
    assert len(pairs) == len(LINEAR) == 58
    for q, t, z, u in LINEAR:
        pairs.remove((q, t, z))
        assert value(u, t, z) % q == 0 and abs(det(matrix(u))) == q
    assert not pairs
    # For primes of higher degree only q<=25 can contribute.
    # At 2, f has irreducible degrees 2 and 3 and s reduces to zero.
    # At 3,5, f is irreducible. At 3 the quadratic splits and at 5 it is inert.
    # At 7 both s and the two roots of the quadratic factor are in F_49.
    # For q>=11 count only degree-two primes in addition to the linear ones.
    higher = {}
    for q in range(2, 26):
        if not prime(q):
            continue
        lin, quad = quad_roots(q)
        split = sum((z*z+2) % q == 0 for z in range(q))
        if q == 2:
            assert (lin, quad, split) == (0, 1, 1)
            # divide f by X^2+X+1 modulo two, quotient X^3+X^2+1
            assert [sum(a*b for i, a in enumerate([1, 1, 1])
                        for j, b in enumerate([1, 0, 1, 1]) if i+j == k) % 2
                    for k in range(6)] == [1, 1, 0, 0, 0, 1]
            higher[q] = [2, 3]
        elif q in (3, 5):
            assert lin == quad == 0 and split == (2 if q == 3 else 0)
            if q == 3:
                higher[q] = [5, 5]
        else:
            if q == 7:
                assert (lin, quad, split) == (0, 1, 0)
            count = 2*quad+(lin if split == 0 else 0)
            if count:
                higher[q] = [2]*count
    assert higher == {2: [2, 3], 3: [5, 5], 7: [2, 2], 23: [2]}
    # For each such q there are no degree-one primes. The displayed norms
    # force prime ideals, and rank 10 modulo q proves distinctness in a pair.
    data = {
        2: [[-1, 0, 0, -1, 0, -1, 0, 0, -1, 1],
            [1, 0, 1, -1, 0, 0, 0, -1, 0, 0]],
        3: [[1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0]],
        7: [[1, 1, -1, 1, -1, -1, 0, 0, 0, 0],
            [-1, -1, 1, -1, 1, -1, 0, 0, 0, 0]],
        23: [[1, 0, 1, -1, -1, 0, 0, 0, 0, 0]],
    }
    for q, rows in data.items():
        assert not any(f(t) % q == 0 for t in range(q)) or not any(
            (z*z+2) % q == 0 for z in range(q))
        assert [abs(det(matrix(v))) for v in rows] == [q**d for d in higher[q]]
        if len(rows) == 2:
            assert rank(matrix(rows[0])+matrix(rows[1]), q) == 10
    print("116 linear and 7 higher-degree primes through norm 640 are principal")


def units():
    u = [[-1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
         [1, 1, 0, 0, -1, 0, 0, 0, 0, 0],
         [-2, -1, 0, -1, 2, 0, -1, 1, 0, 0],
         [1, -2, -1, 2, 0, -1, -1, 2, 0, 0]]
    rows = []
    for w in u:
        assert abs(det(matrix(w))) == 1
        v = [1]+[0]*9
        for _ in range(242):
            v = [x % 9 for x in mul(v, w)]
        v[0] -= 1
        assert all(x % 3 == 0 for x in v)
        rows.append([x//3 % 3 for x in v])
    assert rank(rows, 3) == 4
    print("the four units give independent rows modulo three", rows)


if __name__ == "__main__":
    ideals()
    units()
