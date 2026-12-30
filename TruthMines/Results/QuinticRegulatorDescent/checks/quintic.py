"""Exact certificates for X^5 - X - 1, the units and the degree-81 field.

Only integer arithmetic is used. Coefficient sequences are in ascending order.
"""

from itertools import permutations, product
from math import factorial as fac, isqrt, prod


def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a


def mul(a, b, p=0, cutoff=None):
    if not a or not b:
        return []
    m = len(a) + len(b) - 1
    if cutoff is not None:
        m = min(m, cutoff)
    c = [0] * m
    for i, x in enumerate(a[:m]):
        if x:
            for j, y in enumerate(b[:m-i]):
                c[i+j] += x*y
    return trim(x % p for x in c) if p else trim(c)


def poly_rem(a, b, p):
    a = trim([v % p for v in a])
    d = pow(b[-1], -1, p)
    while len(a) >= len(b):
        t = a[-1] * d
        for i in range(1, len(b)+1):
            a[-i] = (a[-i] - t*b[-i]) % p
        a = trim(a)
    return a


def poly_gcd(a, b, p):
    while b:
        a, b = b, poly_rem(a, b, p)
    return trim(x*pow(a[-1], -1, p) % p for x in a)


def poly_pow(a, n, f, p):
    b = [1]
    while n:
        if n & 1:
            b = poly_rem(mul(b, a, p), f, p)
        a = poly_rem(mul(a, a, p), f, p)
        n //= 2
    return b


def prime(q):
    return q >= 2 and all(q % j for j in range(2, isqrt(q)+1))


def sign(s):
    return (-1)**sum(x > y for i, x in enumerate(s) for y in s[i+1:])


def det(a):
    return sum(sign(s)*prod(a[i][j] for i, j in enumerate(s))
               for s in permutations(range(len(a))))


def disc():
    # Norm of f'(theta) with theta^5 = theta + 1.
    derivative = []
    for j in range(5):
        c = [0] * (5+j)
        c[j], c[j+4] = -1, 5
        for k in reversed(range(5, len(c))):
            c[k-5] += c[k]
            c[k-4] += c[k]
        derivative.append(c[:5])
    return det(derivative)


F = [-1, -1, 0, 0, 0, 1]
X = [0, 1]


def quintic():
    assert disc() == 2869 == 19*151 and prime(19) and prime(151)
    assert mul([1, 1, 1], [1, 0, 1, 1], 2) == [c % 2 for c in F]
    assert poly_gcd(F, [0, -1]+[0]*7+[1], 3) == [1]
    # Even pi > 3 suffices in the Minkowski bound.
    assert 16*120*54 < 4*9*5**5 and 2869 < 54**2
    rows = []
    for a in (X, [-1, 1]):
        x = poly_pow(a, 3**5-1, F, 9)
        x += [0]*(5-len(x))
        x[0] -= 1
        assert all(j % 3 == 0 for j in x)
        rows.append(tuple(j//3 % 3 for j in x))
    assert rows == [(1, 2, 1, 1, 1), (2, 0, 1, 2, 2)]
    assert (rows[0][0]*rows[1][1] - rows[0][1]*rows[1][0]) % 3
    print("discriminant =", disc(), "local unit rows =", rows)
    for q, t, z, target in [(31, 29, 25, (0, 1)), (43, 9, 36, (2, 0))]:
        assert prime(q) and (t**5-t-1) % q == 0
        roots = [pow(z, j, q) for j in range(3)]
        assert len(set(roots)) == 3 and pow(z, 3, q) == 1
        exps = tuple(roots.index(pow(u, (q-1)//3, q)) for u in (t, t-1))
        assert exps == target
        print(f"q = {q}, theta = {t}, zeta = {z}, cubic symbols = {exps}")


def norm_coeffs(r):
    # Truncated norm of sum theta^k t^k/(3k+r)! scaled by (81!)^5.
    d = (81-5*r)//3
    a = [[[0]*(d+1) for j in range(5)] for i in range(5)]
    for j in range(5):
        col = [int(i == j) for i in range(5)]
        for k in range(d+1):
            scale = fac(81)//fac(3*k+r)
            for i in range(5):
                a[i][j][k] = scale*col[i]
            col = [col[4], col[0]+col[4], col[1], col[2], col[3]]
    out = [0]*(d+1)
    for s in permutations(range(5)):
        b = [sign(s)]
        for i in range(5):
            b = mul(b, a[i][s[i]], cutoff=d+1)
        for i, x in enumerate(b):
            out[i] += x
    return out


def resolvent():
    # Traces from averaging over all phase vectors of product one.
    sums = [0]*82
    for r in range(3):
        for k, c in enumerate(norm_coeffs(r)):
            n = 3*k+5*r
            t, rem = divmod(81*fac(n)*c, fac(81)**5)
            assert not rem
            sums[n] += t
    assert sums[0] == 81
    # Newton identities, in descending coefficient order.
    coeff = [1]
    for i in range(1, 82):
        t, rem = divmod(-sum(coeff[i-j]*sums[j] for j in range(1, i+1)), i)
        assert not rem
        coeff.append(t)
    return coeff[::-1]


G = [-1, 0, 0, -1]+[0]*11+[1]


def hensel(x, q, f, df):
    # Four Newton steps to precision q^16, starting with a simple root.
    assert f(x) % q == 0
    m = q
    for _ in range(4):
        m *= m
        x = (x-f(x)*pow(df(x), -1, m)) % m
        assert f(x) % m == 0
    return x


def verify_resolvent(coeff):
    q = 352813
    assert prime(q)
    assert poly_pow(X, q, F, q) == X and poly_pow(X, q, G, q) == X
    r0 = [351798, 336726, 293423, 282658, 251935]
    assert len({pow(x, 3, q) for x in r0}) == 5
    m = q**16
    z = hensel(104616, q, lambda x: x*x+x+1, lambda x: 2*x+1)
    r = [hensel(x, q, lambda x: x**15-x**3-1,
                lambda x: 15*x**14-3*x**2) for x in r0]
    assert prod(r) % m == 1
    sums = []
    for t in product(range(3), repeat=4):
        s = t+((-sum(t)) % 3,)
        sums.append(sum(x*pow(z, e, m) for x, e in zip(r, s)) % m)
    assert len({x % q for x in sums}) == 81
    h = [1]
    for x in sums:
        h = mul(h, [-x, 1], m)
    # Every complex theta has absolute value < 2, so |sum| < 10 and
    # 11^81 bounds each coefficient of the conjugate product.
    assert m > 2*11**81
    assert coeff == [x if 2*x < m else x-m for x in h]
    print("all 81 sums distinct mod", q, "and all coefficients checked mod q^16")


if __name__ == "__main__":
    quintic()
    coeffs = resolvent()
    verify_resolvent(coeffs)
    print("degree-81 polynomial (ascending) =", coeffs)
