"""Finite matrix and residue-field tests for the degree obstruction."""

from itertools import product
from math import isqrt


P = 11
ZERO, ONE = (0, 0), (1, 0)


def conj(u):
    return u[0], -u[1] % P


def add(u, v):
    return (u[0]+v[0]) % P, (u[1]+v[1]) % P


def mul(u, v):
    return (u[0]*v[0]-u[1]*v[1]) % P, (u[0]*v[1]+u[1]*v[0]) % P


def scale(a, x):
    return (a*x[0] % P, a*x[1] % P)


def norm(x):
    return mul(x, conj(x))[0]


def inverse(x):
    return scale(pow(norm(x), -1, P), conj(x))


def order(x):
    u = ONE
    for k in range(1, 121):
        u = mul(x, u)
        if u == ONE:
            return k
    raise ValueError(x)


def matmul(A, B):
    return [[add(mul(A[i][0], B[0][j]), mul(A[i][1], B[1][j]))
             for j in range(2)] for i in range(2)]


def matrix_checks():
    assert all(a*a % P != P-1 for a in range(P))
    lam = (P-1, 1)
    assert norm(lam) == pow(2, 11, P)
    assert add(lam, conj(lam)) == (-24 % P, 0)
    r = mul(lam, inverse(conj(lam)))
    assert order(r) == 4
    roots = [t for t in range(P) if (t*t-4830*t+5**11) % P == 0]
    assert len(roots) == 2 and order((roots[0]*pow(roots[1], -1, P) % P, 0)) == 5

    # Power in the companion algebra, reduced by H^2 = -24 H - 2^11.
    c, b = 1, 0
    for _ in range(120):
        c, b = (-2**11 * b) % 121, (c-24*b) % 121
    assert (c, b) == (78, 77) and pow(2, 120, 121) == 56
    a = (0, 7)
    H = [[a, ZERO], [ZERO, conj(a)]]
    n = 0
    for i, j, k in product(range(P), repeat=3):
        u = (4830*pow(2, -1, P) % P, i)
        v = (j, k)
        det = (norm(u)-norm(v)) % P
        if det != pow(5, 11, P):
            continue
        n += 1
        x = [[u, v], [conj(v), conj(u)]]
        y = [[conj(u), scale(-1, v)], [scale(-1, conj(v)), u]]
        y = [[scale(pow(det, -1, P), z) for z in row] for row in y]
        assert matmul(x, y) == [[ONE, ZERO], [ZERO, ONE]]
        D = matmul(matmul(x, H), y)
        for m in range(2):
            D[m][m] = add(D[m][m], scale(-1, H[m][m]))
        assert D[0][0] == scale(2*norm(v)*pow(det, -1, P), a)
        assert add(D[0][0], D[1][1]) == ZERO
        assert all(z != ZERO for row in D for z in row)
        # Three nonzero coordinates, three distinct conjugation eigenvalues.
        assert len({ONE, r, inverse(r)}) == 3
        # A diagonal matrix commuting with x has equal diagonal entries.
        assert v != ZERO
    assert n == P*(P+1)
    print(f"Matrix check: all {n} possible relative positions of the two Frobenius matrices")


def prime(n):
    return n > 1 and all(n % r for r in range(2, isqrt(n)+1))


def cyclic_field_prime(d):
    for m in range(2, 10000, 2):
        s = m*d + 1
        if prime(s) and pow(P, m, s) != 1:
            return s
    raise ValueError(d)


class Trinomial:
    """Arithmetic in F_11[X]/(X^d + a X^k + b)."""

    def __init__(self, d, k, a, b):
        self.d, self.k, self.a, self.b = d, k, a, b
        self.one = (1,) + (0,)*(d-1)
        self.x = (0, 1) + (0,)*(d-2)

    def add(self, u, v):
        return tuple((c+e) % P for c, e in zip(u, v))

    def shift(self, u, c):
        return ((u[0]+c) % P,) + u[1:]

    def times(self, u, v):
        w = [0]*(2*self.d-1)
        for i, c in enumerate(u):
            if c:
                for j, e in enumerate(v):
                    w[i+j] += c*e
        for i in range(len(w)-1, self.d-1, -1):
            w[i-self.d] -= w[i]*self.b
            w[i-self.d+self.k] -= w[i]*self.a
        return tuple(z % P for z in w[:self.d])

    def power(self, u, n):
        y = self.one
        while n:
            if n % 2:
                y = self.times(y, u)
            n //= 2
            u = self.times(u, u)
        return y

    def irreducible(self):
        # d prime. Every irreducible factor would have degree 1 or d.
        if any((x**self.d + self.a*x**self.k + self.b) % P == 0 for x in range(P)):
            return False
        return self.power(self.x, P**self.d) == self.x

    def inv(self, u):
        v = self.power(u, P**self.d-2)
        assert self.times(u, v) == self.one
        return v

    def trace(self, u):
        y, v = u, u
        for _ in range(1, self.d):
            v = self.power(v, P)
            y = self.add(y, v)
        assert all(z == 0 for z in y[1:])
        return y[0]


def sharpness_check(A):
    """Check the Artin-Schreier and separation steps in the local sharp bound."""
    m = A.d
    zero = (0,)*m
    b = next(x for i in range(1, m) if A.trace(x := A.power(A.x, i)) != 0)
    orbit = []
    y = b
    for i in range(m):
        orbit.append(y)
        y = A.power(y, P)
    assert y == b
    assert len({tuple(c*t % P for t in y)
                for c in range(1, P) for y in orbit}) == (P-1)*m
    # If w^p-w=b then the jth Frobenius sends w to w+shift[j].
    shift = zero
    for j in range(1, P*m+1):
        shift = A.add(shift, orbit[(j-1) % m])
        if j == m:
            assert shift == (A.trace(b),)+(0,)*(m-1)
        assert (shift == zero) == (j == P*m)
    print(f"polynomial degree {(P-1)*m}: {(P-1)*m} separated residues, first return at {P*m}")


def residue_check(d):
    assert prime(d) and d > P
    s = cyclic_field_prime(d)
    A = next(f for k in range(1, d) for a, b in product(range(1, P), repeat=2)
             if (f := Trinomial(d, k, a, b)).irreducible())
    sharpness_check(A)
    orb = [A.x]
    for _ in range(d-1):
        orb.append(A.power(orb[-1], P))
    assert len(set(orb)) == d and A.power(orb[-1], P) == A.x
    assert not set(orb) & {tuple(-z % P for z in x) for x in orb}

    # Trace(A^i) in a power basis; cross-check winning values directly.
    tr = [A.trace(A.power(A.x, i)) for i in range(d)]
    rows = [A.add(A.inv(A.shift(A.x, u)), A.inv(A.shift(A.x, -u))) for u in range(P)]
    for i, c in product(range(1, d), range(P)):
        delta = A.shift(A.power(A.x, i), c)
        vals = [sum(x*y for x, y in zip(tr, A.times(row, delta))) % P for row in rows]
        if all(vals):
            assert vals == [A.trace(A.times(row, delta)) for row in rows]
            assert all((4*d*v) % P for v in vals)
            print(f"d={d}, s={s}, X^{d}+{A.a}X^{A.k}+{A.b}, delta=X^{i}+{c}, traces {vals}")
            return
    raise ValueError(d)


if __name__ == "__main__":
    matrix_checks()
    for degree in (13, 17, 19):
        residue_check(degree)
