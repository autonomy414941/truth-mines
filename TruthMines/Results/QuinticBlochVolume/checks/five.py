"""Class number and unit certificates at 5 for the quintic and Q(i)."""

from itertools import combinations
from math import factorial, isqrt
from fractions import Fraction as Q

from algebra import ONE, T, add, det, mul, norm, power, ratios, scale, sub
from volume import gcd_degree, residue_degrees


# Each row is (absolute norm, a, b), for a+b*(1+sqrt(5))/2.
GENERATORS = (
    (121, (0, -1, -2, 0, 1), (0, -1, 0, 1, 0)),
    (121, (1, 1, 2, 0, -1), (0, 0, -1, 0, 0)),
    (19, (-1, -2, 0, 1, 0), (1, 0, 0, 0, 0)),
    (19, (0, 1, 2, 0, -1), (1, 1, 0, -1, 0)),
    (19, (-1, -1, 2, 1, -1), (0, 0, 2, 0, -1)),
    (19, (0, -1, 0, 1, 0), (1, 2, 1, -1, -1)),
    (31, (-1, -1, -1, 0, 1), (1, 0, -1, 0, 0)),
    (31, (1, 0, 1, 0, -1), (-1, -1, -1, 0, 1)),
    (41, (0, 1, 0, -1, 0), (0, -2, -1, 0, 1)),
    (41, (0, 1, 0, 0, 0), (-1, 1, -1, -1, 1)),
    (61, (2, 2, 1, -1, -1), (-1, 0, 0, 0, 0)),
    (61, (-1, -1, -1, 0, 1), (0, 0, 2, 0, -1)),
    (61, (-1, -2, -1, 1, 1), (-1, 0, 0, 0, 0)),
    (61, (0, 1, 1, -1, 0), (1, 0, -1, 0, 0)),
    (71, (1, 1, 0, 0, 0), (0, 1, 0, -1, 0)),
    (71, (1, 2, 0, -1, 0), (0, -1, 0, 1, 0)),
    (89, (0, 0, -1, -1, 1), (0, 1, 2, 0, -1)),
    (89, (1, 0, 0, 0, 0), (-1, -1, 0, 0, 0)),
    (101, (0, -1, -2, 0, 1), (0, -1, 1, 0, 0)),
    (101, (0, -1, -1, 0, 1), (0, 1, 2, 0, -1)),
    (101, (1, -1, 0, 0, 0), (-1, -1, 0, 1, 0)),
    (101, (0, 0, -1, 0, 0), (0, 1, 2, 0, -1)),
    (101, (0, 2, 1, 0, -1), (0, -1, 1, 0, 0)),
    (101, (0, 2, 0, -1, 0), (-1, -1, 0, 1, 0)),
    (109, (-1, -2, 0, 1, 0), (0, 0, -1, 0, 1)),
    (109, (0, -1, -2, 0, 1), (1, -1, -1, 1, 0)),
)

UNITS = (
    ((0, 0, 0, 0, 0), ONE),
    ((0, -1, 2, 1, -1), (1, 2, 0, -1, 0)),
    ((1, 2, 0, -1, 0), (0, -1, 0, 0, 0)),
    ((-1, -1, 0, 1, 0), ONE),
)


def n10(a, b):
    return abs(norm(sub(add(mul(a, a), mul(a, b)), mul(b, b))))


def class_bound():
    disc = 4511**2*5**5
    assert Q(400, 314)**2*(isqrt(disc)+1)*factorial(10)/10**10 < 149
    small = {}
    for p in range(2, 149):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        roots = [u for u in range(p) if (u**5-2*u**3-u**2+1) % p == 0]
        vals = [v for v in range(p) if (v**2-v-1) % p == 0]
        for u in roots:
            for v in vals:
                small[(p, u, v)] = False
        if p < 11:
            assert residue_degrees(p) == [5]
        if p == 11:
            assert sorted(residue_degrees(p)) == [2, 3] and len(vals) == 2
            for v in vals:
                small[(p*p, None, v)] = False
    for q, a, b in GENERATORS:
        assert n10(a, b) == q
        hits = []
        for size, u, v in small:
            if size != q:
                continue
            z = add(a, scale(b, v))
            if u is None:
                ok = (gcd_degree([1, 0, -1, -2, 0, 1], z, 11) == 2)
            else:
                ok = (sum(x*u**i for i, x in enumerate(z)) % q == 0)
            if ok:
                hits.append((size, u, v))
        assert len(hits) == 1
        small[hits[0]] = True
    assert len(small) == len(GENERATORS) == 26 and all(small.values())
    print("26 primes in the Minkowski range of F(sqrt(5)), all principal")


def local_units():
    rows = []
    for a, b in UNITS:
        assert n10(a, b) == 1
        den = add(scale(a, 2), b)
        inv = power(den, 5**5-2, 5)
        assert tuple(x % 5 for x in mul(den, inv)) == ONE
        rows.append(tuple(x % 5 for x in mul(b, inv)))
    assert any(det([[row[j] for j in cols] for row in rows]) % 5
               for cols in combinations(range(5), 4))
    print("four independent square-root coefficients at 5:", rows)


def gaussian():
    # Q(zeta_20). A polynomial of norm five and its conjugate suffice.
    assert Q(400, 314)**4*2000*factorial(8)/8**8 < 13
    assert all(pow(p, j, 20) != 1 for p in (3, 7, 11)
               for j in range(1, 4) if p**j < 13)
    matrix = []
    for i in range(8):
        v = [0]*i + [0, 0, 1, 0, 0, 0, 1, -1]
        for k in range(len(v)-1, 7, -1):
            # X^8 = X^6-X^4+X^2-1.
            for j in range(1, 5):
                v[k-2*j] += (-1)**(j-1)*v[k]
        matrix.append(v[:8])
    assert abs(det(matrix)) == 5
    print("Minkowski bound < 13 and norm-five generator in Q(zeta_20)")


TABLE = (0, 0, 0, 4, 2, 0, 3, 1, 2, 4, 1, 4, 2, 4, 2, 2, 4, 0, 0, 2, 2, 0,
         0, 2, 1, 4, 4, 1, 1, 1, 1, 3, 4, 4, 4, 4, 4, 4, 2, 1, 0, 2, 4, 4,
         4, 0, 1, 1, 1, 3, 0, 4, 3, 1, 1, 1, 1, 1, 1, 2, 4, 4, 4, 4, 1, 1,
         4, 3, 0, 0, 3, 3, 0, 0, 1, 3, 3, 1, 3, 1, 4, 1, 3, 4, 2, 0, 3, 1, 0)


def functional():
    def reduce(z):
        return sum((x+34*y)*78**k for k, (x, y) in enumerate(zip(*z))) % 89

    assert (78**5-2*78**3-78**2+1) % 89 == (34**2+1) % 89 == 0
    assert len(TABLE) == 89 and TABLE[0] == TABLE[1] == 0 and TABLE[34] == 4
    for x in range(2, 89):
        assert (TABLE[x]+TABLE[1-x]) % 5 == 0
        assert (TABLE[x]+TABLE[pow(x, -1, 89)]) % 5 == 0
        for y in range(2, 89):
            z = y*pow(x, -1, 89) % 89
            v = (1-x)*pow(1-y, -1, 89) % 89
            assert (TABLE[x]-TABLE[y]+TABLE[z]-TABLE[z*v % 89]+TABLE[v]) % 5 == 0
    total = 0
    for w, u, v in ratios():
        a, b = reduce(u), reduce(v)
        assert a or b
        if b:
            total += w*TABLE[a*pow(b, -1, 89) % 89]
    assert total % 5 == 1
    print("reduced Bloch functional at 89 on the cycle and on [i]:", total % 5, TABLE[34])


if __name__ == "__main__":
    class_bound()
    local_units()
    gaussian()
    functional()
