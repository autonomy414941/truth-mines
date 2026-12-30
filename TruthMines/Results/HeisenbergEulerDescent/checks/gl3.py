"""Weight-20, rank-three example over Q(sqrt(-2), zeta_3).

Exact Fourier coefficients, Kummer prescriptions, 3-adic principal roots and
direct cyclic determinant denominators. All arithmetic uses integers.
"""

from math import isqrt, prod

from propagation import cyclic_product, valuation


# q, x, y with q=x^2+2y^2, generator mod q, reduction of zeta_3
DATA = [(1171, 17, 21, 2, 420), (1801, 1, 30, 11, 1727)]


def coefficients(n):
    # E(t)^4 from the Euler pentagonal and Jacobi cube identities.
    c = [0]*(n+1)
    for j in range(-isqrt(2*n), isqrt(2*n)+1):
        a = j*(3*j-1)//2
        if a > n:
            continue
        for k in range(isqrt(2*n)+1):
            b = k*(k+1)//2
            if a+b <= n:
                c[a+b] += (-1)**((j+k) % 2)*(2*k+1)
    # Independently expand the eta product by repeated binomial convolution.
    series = [0, 1]+[0]*(n-1)
    for j in range(1, n):
        for shift in [j]*4+[5*j]*4:
            for i in range(n, shift-1, -1):
                series[i] -= series[i-shift]
    for i in range(1, n+1):
        assert series[i] == sum(c[i-1-5*j]*c[j] for j in range((i-1)//5+1))
    return series


def lift(p, a, b, n, root):
    # root^2+a root+b vanishes modulo p^n.
    for j in range(1, n):
        root, = [root+i*p**j for i in range(p)
                 if ((root+i*p**j)**2+a*(root+i*p**j)+b) % p**(j+1) == 0]
    return root


def generator_exponent(q, precision):
    assert q % 3 == 1
    u = 0
    for j in range(precision-1):
        u, = [u+i*3**j for i in range(3)
              if (pow(4, u+i*3**j, 3**(j+2))-q) % 3**(j+2) == 0]
    return u


def arithmetic():
    co = coefficients(DATA[-1][0])
    C = prod(d[0] for d in DATA)
    A, B = 1+54*C, 1+C**3*(1+54*C)
    assert valuation(A, 7, 6) == valuation(B, 11, 6) == 1
    assert A*B % 13 and B % 7 and A % 11
    print("radicands", A, B)
    k = lift(3, 0, 2, 6, 1)
    points = []
    slopes = []
    for q, x, y, g, z in DATA:
        assert all(q % i for i in range(2, isqrt(q)+1))
        assert x*x+2*y*y == q
        assert len({pow(g, j, q) for j in range(q-1)}) == q-1
        assert z == pow(g, (q-1)//3, q)
        assert A % q == B % q == 1
        assert co[q] % 3 == 0
        e = generator_exponent(q, 6)
        w, rem = divmod(e, 3)
        assert not rem and w % 3
        points.append((q, z, pow(g, w % 3, q)))
        u = pow(x+y*k, 14, 729)
        v = pow(u, pow(w, -1, 81), 243)
        assert valuation(v-1, 3, 5) == 1
        slopes.append(v)
        print(q, "coefficient", co[q], "exponent", e, "w", w, "Hecke", u, "unit part", v)
    assert slopes == [130, 103] and valuation(slopes[0]-slopes[1], 3, 5) == 3
    points.append((169, lift(13, 1, 1, 2, 3), 13))
    M = prod(t[0] for t in points)
    c0 = c1 = 0
    for m, z, g in points:
        zi = pow(z, -1, m)
        t = (g-1)*pow(z-zi, -1, m)
        basis = (M//m)*pow(M//m, -1, m)
        c0 += (1-zi*t)*basis
        c1 += t*basis
    c0, c1 = c0 % M, c1 % M
    for m, z, g in points:
        assert (c0+z*c1-g) % m == (c0+pow(z, -1, m)*c1-1) % m == 0
    print("central multiplier", c0, c1)
    return co


def local_factor(q, x, y, aq, n, precision):
    # det(1-F X) for Sym^2 tensor the fourteenth power of the generator.
    mod = 3**precision
    s = lift(3, 0, 2, precision, 1)
    b = pow(x+y*s, 14, mod)*pow(q, -n, mod) % mod
    t = aq**2-q**3
    P = [1, -t*b % mod, t*q**3*b**2 % mod, -q**9*b**3 % mod]
    assert [v % 3 for v in P] == [1, 1, 2, 2]
    return P


def inverse_cyclic(P, size, mod):
    # Use the companion matrix and det(sum_{i<size} (F X)^i).
    # This gives a cleared cyclic inverse with denominator det(1-F^size).
    eye = [[int(i == j) for j in range(3)] for i in range(3)]
    F = [[0, 0, -P[3]], [1, 0, -P[2]], [0, 1, -P[1]]]
    m = eye
    powers = [[[] for _ in range(3)] for _ in range(3)]
    for _ in range(size):
        for i in range(3):
            for j in range(3):
                powers[i][j].append(m[i][j])
        m = [[sum(m[i][h]*F[h][j] for h in range(3)) % mod
              for j in range(3)] for i in range(3)]

    def mul(a, b):
        t = [0]*size
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    t[(i+j) % size] += x*y
        return [v % mod for v in t]

    d = 0
    adj = [0]*size
    for a, b, c, sign in ((0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1),
                          (0, 2, 1, -1), (1, 0, 2, -1), (2, 1, 0, -1)):
        d += sign*prod(eye[i][j]-m[i][j] for i, j in enumerate((a, b, c)))
        w = mul(mul(powers[0][a], powers[1][b]), powers[2][c])
        adj = [(x+sign*y) % mod for x, y in zip(adj, w)]
    d %= mod
    assert mul(P, adj) == [d]+[0]*(size-1)
    return adj, d


def apply(P, w, a, size, mod):
    z = [(1, 0), (0, 1), (-1, -1)]
    out = [(0, 0)]*size
    for i, c in enumerate(P):
        r = w*i % size
        u, v = z[(a*i) % 3]
        b, d = out[r]
        out[r] = ((b+c*u) % mod, (d+c*v) % mod)
    return out


def check_layer(co, n, j):
    size = 3**(j-1)  # generator t^3, embedded in the order-3^j cyclic ring
    precision = 6*j*3**max(j-4, 0)+10
    mod = 3**precision
    den = 1
    t = [(1, 0)]+[(0, 0)]*(size-1)
    for i, (q, x, y, _, _) in enumerate(DATA):
        P = local_factor(q, x, y, co[q], n, precision)
        adj, d = inverse_cyclic(P, size, mod)
        assert valuation(d, 3, precision) == j
        w = generator_exponent(q, j+1)//3
        left, right = (w, 0) if i == 0 else (0, w)
        t = cyclic_product(t, apply(P, w, left, size, mod), mod)
        t = cyclic_product(t, apply(adj, w, right, size, mod), mod)
        den = den*d % mod
    results = []
    for r in range(1+max(j-4, 0)):
        t = cyclic_product(cyclic_product(t, t, mod), t, mod)
        den = pow(den, 3, mod)
        h = valuation(den, 3, precision)
        assert h == 2*j*3**(r+1) and h+4 < precision
        val = min(min(2*valuation((a+b-den*(i == 0)) % mod, 3, precision),
                      1+2*valuation(b, 3, precision))
                  for i, (a, b) in enumerate(t))-2*h
        assert (val >= 3) == (j < 4+r)
        if j >= 4:
            assert val == 2*(4+r-j)+1
        results.append(val)
    return results


if __name__ == "__main__":
    co = arithmetic()
    for n in (-2, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23):
        print("twist", n, "minimum valuations", [check_layer(co, n, j)
                                                  for j in range(2, 6)])
