"""Integral logarithm spans and direct rational Euler quotients at the first failure."""

from fractions import Fraction
from math import comb
from functools import lru_cache


def conv(x, y, p, m):
    z = [0]*m
    for i, u in enumerate(x):
        if u:
            for j in range(min(len(y), m-i)):
                z[i+j] += u*y[j]
    return [a % p for a in z]


def log_column(p, k, degree):
    """Compute (H(X)^p/H(X^p)-1)/p in T=X-1, then change to powers of X."""
    m = p**k
    num = [0]*m
    for j in range(1, p):
        b = comb(p, j)//p
        if degree*j < m:
            num[degree*j] += b
        if p*(degree-1)+j < m:
            num[p*(degree-1)+j] -= b*degree
    inv = [0]*m
    for i in range(0, m, p*degree):
        inv[i] = (-1)**(i//(p*degree))
    v = conv(num, inv, p, m)
    assert not any(v[:degree]) and v[degree] == 1
    return to_group_basis(p, k, tuple(v))


@lru_cache(maxsize=None)
def to_group_basis(p, k, coeff):
    m = p**k
    out = [0]*m
    for degree, x in enumerate(coeff):
        if x:
            for j in range(degree+1):
                out[j] += x*(-1)**(degree-j)*comb(degree, j)
    return tuple(0 if i % p == 0 else x % p for i, x in enumerate(out))


def rank(p, columns):
    pivots = {}
    for x in columns:
        v = list(x)
        for i, c in enumerate(v):
            if not c:
                continue
            if i in pivots:
                w = pivots[i]
                for j in range(i, len(v)):
                    v[j] = (v[j] - c*w[j]) % p
            else:
                pivots[i] = [a*pow(c, -1, p) % p for a in v]
                break
    return len(pivots)


def check_span(p, N):
    dim = 0
    for k in range(1, N):
        m = p**k
        cols = [log_column(p, k, d) for d in range(2, m)]
        assert all(sum(i*c for i, c in enumerate(x)) % p == 0 for x in cols)
        assert rank(p, cols) == m-m//p-1
        dim += (p-1)*rank(p, cols)
    assert dim == (p-1)*(p**(N-1)-N)
    print(f"p={p}, N={N}: dimension {dim} of {(p-1)*p**(N-1)}")


# The next computation uses the group basis directly, without logarithms.
def inverse_cyclic(x):
    """Solve x*y=1 over the rationals in Q[C_m] by exact elimination."""
    n = len(x)
    a = [[Fraction(x[(i-j) % n]) for j in range(n)] + [Fraction(i == 0)] for i in range(n)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if a[i][j])
        a[pivot], a[j] = a[j], a[pivot]
        c = a[j][j]
        a[j] = [z/c for z in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [u-a[i][j]*v for u, v in zip(a[i], a[j])]
    return [row[-1] for row in a]


def product3(x, y):
    """Exact cyclic convolution of coefficient pairs for 1,zeta_3."""
    n = len(x)
    out = [[Fraction(0), Fraction(0)] for _ in range(n)]
    for i, (a, b) in enumerate(x):
        if a or b:
            for j, (c, d) in enumerate(y):
                k = (i+j) % n
                out[k][0] += a*c-b*d
                out[k][1] += a*d+b*c-b*d
    return out


def mod3(c):
    return c.numerator*pow(c.denominator, -1, 3) % 3


def direct(k, degree, a):
    m = 3**k
    n = m*3
    # H=1+(X-1)^degree. A constant normalizing factor cancels.
    P = [0]*n
    P[0], P[m] = 4, -1
    for i in range(degree+1):
        P[i] += 3*comb(degree, i)*(-1)**(degree-i)
    inv = [(x, 0) for x in inverse_cyclic(P)]
    roots = [(1, 0), (0, 1), (-1, -1)]
    shift = [[x*c for c in roots[(a*i) % 3]] for i, x in enumerate(P)]
    ratio = product3(shift, inv)
    S = product3(product3(ratio, ratio), ratio)
    S[0][0] -= 1
    C = log_column(3, k, degree)
    out = []
    for i, (x, y) in enumerate(S):
        # Divide by pi using 1/pi = (-2-zeta)/3.
        actual = mod3((-2*x+y)/3), mod3((-x-y)/3)
        u, v = [(0, 0), (1, 0), (1, 1)][(a*i) % 3]
        assert actual == (C[i % m]*u % 3, C[i % m]*v % 3)
        out.extend(actual)
    return out


if __name__ == "__main__":
    for prime, layer in ((3, 5), (5, 4), (7, 3), (11, 3)):
        check_span(prime, layer)
    for k in (1, 2):
        out = [direct(k, d, a) for d in range(2, 3**k) for a in (1, 2)]
        assert rank(3, out) == 2*(2*3**(k-1)-1)
        print(f"p=3, cyclic order={3**(k+1)}: all {len(out)} direct quotients agree")
