"""Weight-twelve local prescriptions at 11, genus 11 and all 121 weight residues."""

from fractions import Fraction
from math import comb

from moments import log_column, rank

p, M, q = 11, 11, 12
mod = p**3
kappa = 1170


def transpose(a):
    return [list(row) for row in zip(*a)]


def mm(a, b):
    bt = transpose(b)
    return [[sum(u*v for u, v in zip(row, col)) % mod for col in bt] for row in a]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def invert(a):
    n = len(a)
    b = [r+s for r, s in zip(a, identity(n))]
    for i in range(n):
        j = next(j for j in range(i, n) if b[j][i] % p)
        b[i], b[j] = b[j], b[i]
        b[i] = [x*pow(b[i][i], -1, mod) % mod for x in b[i]]
        for j in range(n):
            if i != j:
                b[j] = [(x-b[j][i]*y) % mod for x, y in zip(b[j], b[i])]
    ans = [row[n:] for row in b]
    assert mm(a, ans) == identity(n)
    return ans


def companion(P):
    g = len(P)-1
    assert P[0] == 1 and P[g] % p
    a = [[int(i == j+1) for j in range(g)] for i in range(g)]
    for i in range(g):
        a[i][-1] = -P[g-i] % mod
    return a


def join(a, b):
    g = len(a)
    return [row+[0]*g for row in a] + [[0]*g+row for row in b]


def bareiss(A, t):
    """det(I-tA) over Z before reduction, with exact divisions."""
    n = len(A)
    y = [[int(i == j)-t*A[i][j] for j in range(n)] for i in range(n)]
    prev, sign = 1, 1
    for i in range(n-1):
        r = next((j for j in range(i, n) if y[j][i]), None)
        if r is None:
            return 0
        if r != i:
            sign *= -1
            y[i], y[r] = y[r], y[i]
        for j in range(i+1, n):
            for k in range(i+1, n):
                m = y[j][k]*y[i][i]-y[j][i]*y[i][k]
                new, rem = divmod(m, prev)
                assert not rem
                y[j][k] = new
        prev = y[i][i]
    return sign*y[-1][-1]


def determinant_polynomial(A):
    """Interpolate in the binomial basis. Never divide modulo p^3."""
    y = [bareiss(A, t) for t in range(len(A)+1)]
    poly = [Fraction(0)]*len(y)
    basis = [Fraction(1)]
    while y:
        for i, b in enumerate(basis):
            poly[i] += b*y[0]
        y = [v-u for u, v in zip(y, y[1:])]
        k = len(basis)-1
        basis = [(x-k*z)/(k+1) for x, z in zip([Fraction(0)]+basis, basis+[Fraction(0)])]
    assert all(x.denominator == 1 for x in poly)
    return [int(x) % mod for x in poly]


def multiply(A, B, n=0, m=mod):
    C = [0]*(n if n else len(A)+len(B)-1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            C[(i+j) % len(C)] += a*b
    return [c % m for c in C]


def scale_variable(A, a):
    return [x*pow(a, i, mod) % mod for i, x in enumerate(A)]


def cyclic_power(A, n, e, m):
    z = [1]+[0]*(n-1)
    for _ in range(e):
        z = multiply(z, A, n, m)
    return z


def check(d):
    H = [int(i == 0)+(-1)**(d-i)*comb(d, i) for i in range(d+1)]
    assert sum(H) == 1
    P = [1]+[0]*(M-1)+[-1]
    for i, c in enumerate(H):
        P[i] += p*c
    P = [x*pow(P[0], -1, mod) % mod for x in P]
    A = [[x*pow(kappa, -1, mod) % mod for x in row] for row in companion(P)]
    J = join(A, [[q*x % mod for x in row] for row in transpose(invert(A))])
    omega = [[(int(j == M+i)-int(i == M+j)) % mod for j in range(2*M)] for i in range(2*M)]
    assert mm(transpose(J), mm(omega, J)) == [[q*x % mod for x in row] for row in omega]
    D = determinant_polynomial(J)
    reciprocal = [c*pow(P[-1], -1, mod) % mod for c in reversed(P)]
    assert D == multiply(scale_variable(P, pow(kappa, -1, mod)),
                         scale_variable(reciprocal, q*kappa))
    scalar = pow(q, 11*pow(2, -1, p**2), mod)
    assert scalar**2 % mod == pow(q, 11, mod)
    for n in range(p**2):
        b = scalar*pow(q, -n, mod) % mod
        E = scale_variable(D, b*kappa)
        other = scale_variable(reciprocal, b*q*kappa**2)
        assert sum(other) % p != 0
        assert E == multiply(scale_variable(P, b), other)
        rank44 = multiply(E, E)
        # Restriction to all lower roots in the unsplit cyclic ring.
        actual = multiply(rank44, [1], M)
        HH = multiply(H, H, M)
        rest = multiply(other, other, M)
        assert actual == [p*p*(c % p) for c in multiply(HH, rest, M)]
    # The top conductor correction modulo 11 is the group-basis quotient
    # of H^11 in the rank-M cyclic algebra. Its denominator is 1 mod 11.
    W = cyclic_power(H, M, p, p*p)
    assert W[0] % p == 1 and all(x % p == 0 for x in W[1:])
    c = [0]+[x//p for x in W[1:]]
    assert tuple(c) == log_column(p, 1, d)
    # Two equal factors from the two modular eigenvalues.
    result = []
    for a in range(1, p):
        col = []
        for u in range(1, p):
            # (zeta^(a*u)-1)/(zeta-1) in basis 1,...,zeta^(p-2).
            col += [2*c[u]*int(j < (a*u) % p) % p for j in range(p-1)]
        result.append(col)
    return result


if __name__ == "__main__":
    assert kappa % p == 4 and pow(kappa, 5, mod) == 1
    assert len({pow(q, n, mod) for n in range(p**2)}) == p**2
    cols = []
    for degree in range(2, M):
        cols.extend(check(degree))
    assert len(cols) == rank(p, cols) == 90
    print("Nine symplectic blocks, all 121 weight residues modulo 1331, rank 90 verified")
