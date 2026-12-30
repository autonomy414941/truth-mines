"""Exact checks for the examples in arithmetic.md. Use Python 3.10 or later.

No external packages, data downloads or probabilistic tests. Coefficients run
from constant term upwards. The general arguments are in the accompanying
notes. This script checks particular instances and some independent ranks.
"""

from itertools import product
from math import comb


def trim(f, p):
    out = [x % p for x in f]
    while out and not out[-1]:
        out.pop()
    return out


def mul(f, g, p):
    a = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            a[i + j] += x * y
    return trim(a, p)


def rem(f, g, p):
    r = trim(f, p)
    while len(r) >= len(g):
        c = r[-1] * pow(g[-1], -1, p)
        k = len(r) - len(g)
        for j, x in enumerate(g):
            r[k + j] -= c * x
        r = trim(r, p)
    return r


def factor_degrees(f, p):
    """Degrees of distinct roots in all finite subfields, by Frobenius."""
    f = trim(f, p)
    xp = [0, 1]
    factors = []
    for d in range(1, len(f)):
        y = [1]
        for _ in range(p):
            y = rem(mul(y, xp, p), f, p)
        xp = y
        g = xp + [0, 0]
        g[1] -= 1
        a, b = f, trim(g, p)
        while b:
            a, b = b, rem(a, b, p)
        new = len(a) - 1 - sum(j for j in factors if d % j == 0)
        assert new >= 0 and new % d == 0
        factors += [d] * (new // d)
    # A repeated factor would contribute to the gcd just once.
    assert sum(factors) == len(f) - 1
    return factors


def ramanujan_tau(n):
    f = [1] + [0] * (n - 1)
    for i in range(1, n):
        for _ in range(24):
            for j in range(n - 1, i - 1, -1):
                f[j] -= f[j - i]
    return f[-1]


def tensor_factor(trace, det, degree):
    """Product of two degree-d geometric sums by symmetric recurrence."""
    power_sum = [2, trace]
    for _ in range(2, degree + 1):
        power_sum.append(trace * power_sum[-1] - det * power_sum[-2])
    f = [0] * (2 * degree + 1)
    for i in range(degree + 1):
        f[2 * i] += det**i
        for j in range(i + 1, degree + 1):
            f[i + j] += det**i * power_sum[j - i]
    return f


def arithmetic_inputs():
    f = [-4, -2] + [0] * 8 + [1]
    facts = {p: factor_degrees(f, p) for p in (7, 5, 13)}
    assert facts == {7: [10], 5: [1, 9], 13: [1, 2, 7]}
    # v_7(A)=1, v_19(B)=1. The two embeddings of zeta have residues 2 and 4.
    assert 1 + 2**3 * 7 == 3 * 19
    assert pow(3, 2, 7) == 2 and pow(2, -1, 7) == 4
    assert all((x**2 + x + 1) % 7 == 0 for x in (2, 4))
    assert 3 not in {pow(x, 3, 7) for x in range(7)}
    tau = ramanujan_tau(7)
    assert tau == -16744
    P = tensor_factor(tau, 7**11, 9)
    assert trim(P, 3) == mul([1] * 10, [1] * 10, 3)
    assert len(P) == 19 and P[-1] == 7**99 and sum(P) % 3 == 1
    print(f"Factor degrees {facts}, tau(7) = {tau}, degree {len(P)-1}")
    return P


# O/(3*pi) = {a + b*pi : a mod 9, b mod 3}, pi^2 = -3.
# Do arithmetic directly in this ring, without using the derivative shortcut.
ZERO, ONE = (0, 0), (1, 0)


def add(x, y):
    return ((x[0] + y[0]) % 9, (x[1] + y[1]) % 3)


def times(x, y):
    a, b = x
    c, d = y
    return ((a * c - 3 * b * d) % 9, (a * d + b * c) % 3)


def zeta(j):
    return ((1 - 3 * (j * (j - 1) // 2)) % 9, j % 3)


def cyclic_mul(a, b):
    M = len(a)
    assert M == len(b)
    out = [ZERO] * M
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i + j) % M] = add(out[(i + j) % M], times(x, y))
    return out


def evaluate(P, n, M, sign, exponent=1):
    """Evaluate at zeta^sign * 7^(-n) * t^exponent, modulo 3*pi."""
    out = [ZERO] * M
    for i, c in enumerate(P):
        j = exponent * i % M
        term = times((c * pow(7, -n * i, 9) % 9, 0), zeta(sign * i))
        out[j] = add(out[j], term)
    return out


def root_image(a, k):
    """Keep O separate while imposing Phi_(3^k)(t)=0."""
    if k == 0:
        return central_image(a, 1, 0)
    e = 3 ** (k - 1)
    out = list(a)
    out += [ZERO] * max(0, 2 * e - len(out))
    for i in range(len(out) - 1, 2 * e - 1, -1):
        x = times((-1, 0), out[i])
        for j in (i - e, i - 2 * e):
            out[j] = add(out[j], x)
    return out[:2 * e]


def central_image(a, m, j):
    """Impose t^m = zeta^j."""
    out = [ZERO] * m
    for i, x in enumerate(a):
        out[i % m] = add(out[i % m], times(x, zeta(j * (i // m))))
    return out


def graph_norm(a):
    out = [ONE] + [ZERO] * (len(a) - 1)
    for j in range(3):
        out = cyclic_mul(out, [times(x, zeta(j * i)) for i, x in enumerate(a)])
    return out


def check_at_seven(P):
    # All residue classes of integer twists, since 7 has order 3 mod 9.
    assert {pow(7, -n, 9) for n in range(3)} == {1, 4, 7}
    for n in range(7, 10):
        for M in (1, 3, 9, 27):
            a, b = [evaluate(P, n, M, sign) for sign in (1, -1)]
            for v in (a, b):
                assert sum(x[0] for x in v) % 3 == 1
            assert (a == b) == (M < 9)
            assert all(x[0] % 3 == y[0] % 3 for x, y in zip(a, b))
            if M != 9:
                continue
            assert cyclic_mul(a, cyclic_mul(a, a)) == cyclic_mul(b, cyclic_mul(b, b))
            assert all(root_image(a, k) == root_image(b, k) for k in range(3))
            assert all(central_image(a, 3, j) == central_image(b, 3, j) for j in range(3))
            assert graph_norm(a) == graph_norm(b)
            # Divide a-b by pi and reduce mod pi. The denominator is a unit.
            delta = [(x[1] - y[1]) % 3 for x, y in zip(a, b)]
            order = next(k for k in range(M)
                         if sum(x * comb(i, k) for i, x in enumerate(delta)) % 3)
            assert order == 7
    print("N = 0,1,2,3 lifts = yes,yes,no,no. First failure has order 3.")
    print("All roots, central lines and graph norms pass at N = 2. T-order mod pi = 7.")


def check_phase():
    Q = [1, ramanujan_tau(7), 7**11]
    for n in range(3):
        raw = [evaluate(Q, n, 1, j)[0] for j in (0, 1, -1)]
        assert raw[0][0] % 3 == 1 and raw[0][1] == 0
        inv = (pow(raw[0][0], -1, 9), 0)
        a, b = [times(inv, v) for v in raw[1:]]
        assert a == times((-2, 0), zeta(1)) and b == times((-2, 0), zeta(-1))
        assert times(a, b) == (4, 0) and a == times(zeta(2), b)
        products = {times(x, y) for x in (ONE, a, times(a, a))
                    for y in (ONE, b, times(b, b))}
        assert len(products) == 9
    print("Individual phase-example classes generate all 9 elements at N = 0.")


def rank(rows, p):
    basis = {}
    for r in rows:
        v = list(r)
        for i in range(len(v)):
            if v[i] % p:
                if i not in basis:
                    c = pow(v[i], -1, p)
                    basis[i] = [(x * c) % p for x in v]
                    break
                v = [(x - v[i] * y) % p for x, y in zip(v, basis[i])]
    return len(basis)


def check_ranks(p, N):
    """Matrix columns for the simultaneous evaluations of monomials pi^b t^i."""
    M, m = p**N, p ** (N - 1)
    cols = []
    for b, i in product(range(p - 1), range(M)):
        lines = [0] * (p * m * (p - 1))
        for j, e in product(range(p), range(p - 1 - b)):
            # t^i -> t^(i mod m) * (1+pi)^(j floor(i/m))
            lines[(j * m + i % m) * (p - 1) + b + e] = comb(j * (i // m), e) % p
        roots = []
        for k in range(N + 1):
            poly = [0] * (i + 1)
            poly[i] = 1
            cyclo = [-1, 1] if not k else [
                int(u % (p ** (k - 1)) == 0) for u in range((p - 1) * p ** (k - 1) + 1)
            ]
            v = rem(poly, cyclo, p)
            for j in range(len(cyclo) - 1):
                for e in range(p - 1):
                    roots.append(v[j] if j < len(v) and b == e else 0)
        cols.append((lines, roots))
    n = (p - 1) * M
    dims = (n - rank([a for a, _ in cols], p),
            n - rank([a + b for a, b in cols], p))
    assert dims == (m * p * (p - 1) // 2, m * (p - 1))
    print(f"p = {p}, N = {N}, section and joint nullities = {dims}")


def check_family(p, h):
    """Independent difference numerator in the basis 1,pi,...,pi^(p-2)."""
    d = p**h
    for P in ([1] * (d + 1), mul([1] * (d + 1), [1] * (d + 1), p)):
        # None of these terms uses division in a ring with zero divisors.
        components = [[] for _ in range(p - 1)]
        for i, c in enumerate(P):
            for b, component in enumerate(components):
                coeff = comb(i % p, b + 1) - comb(-i % p, b + 1)
                component.append(c * coeff % p)
        k = (p - 1) * p ** (h - 1)
        phi = [int(j % (d // p) == 0) for j in range(k + 1)]
        previous = [-1] + [0] * (d // p - 1) + [1]
        current = [-1] + [0] * (d - 1) + [1]
        assert all(not rem(c, phi, p) for c in components)
        assert all(not rem(c, previous, p) for c in components)
        assert rem(components[0], current, p)
    print(f"p = {p}, relative layer h = {h}, both Euler polynomials pass roots and fail jointly.")


def heisenberg(u, v):
    # Coordinates x^a y^b z^c t^d, with xy = z yx.
    a, b, c, d = u
    e, f, g, k = v
    return ((a + e) % 3, (b + f) % 3, (c + g - b * e) % 3, (d + k) % 9)


def check_groups():
    G = list(product(range(3), range(3), range(3), range(9)))
    one = (0, 0, 0, 0)
    z = (0, 0, 1, 0)
    kernels = set()
    # All maps to C3, up to their kernels. Check actual commutators.
    for a, b, d in product(range(3), repeat=3):
        if (a, b, d) == (0, 0, 0):
            continue
        J = frozenset(g for g in G if (a * g[0] + b * g[1] + d * g[3]) % 3 == 0)
        kernels.add(J)
    assert len(kernels) == 13
    n_ab, n_split = 0, 0
    for J in kernels:
        assert len(J) == 81 and z in J
        ab = all(heisenberg(x, y) == heisenberg(y, x) for x, y in product(J, repeat=2))
        projection = {g[:3] for g in J}
        if ab:
            n_ab += 1
            assert len(projection) == 9
        else:
            assert len(projection) == 27
            assert any(g[3] == 0 and g[:2] != (0, 0) for g in J)
            if all(heisenberg(heisenberg(g, g), g) == one for g in J):
                n_split += 1
    assert (n_ab, n_split) == (4, 1)
    center = [x for x in G if all(heisenberg(x, y) == heisenberg(y, x) for y in G)]
    lines = {frozenset((one, x, heisenberg(x, x))) for x in center
             if x != one and heisenberg(heisenberg(x, x), x) == one}
    assert len(center) == 27 and len(lines) == 4 and sum(z in l for l in lines) == 1
    print("13 maximal subgroups (4 abelian, 1 split graph, 8 nonsplit), 4 central lines.")


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check_at_seven(arithmetic_inputs())
    check_phase()
    check_groups()
    for p, n in ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 2)):
        check_ranks(p, n)
    for p, h in ((3, 2), (3, 3), (3, 4), (5, 2), (5, 3), (7, 2), (11, 2)):
        check_family(p, h)


if __name__ == "__main__":
    main()
