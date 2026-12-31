#!/usr/bin/env python3
"""Exact tests of the fixed-weight source using real signed Pauli monomials.

Convention (x,z) acts by |r> -> (-1)^(z.r) |r xor x>.  Coefficients are
rational.  The normalized trace of a linear combination is its I coefficient.
No array whose size is the logical Hilbert space dimension is needed.
"""

from fractions import Fraction as Q


def phase(s, t):
    return 1 - 2 * ((s & t).bit_count() % 2)


def add(*terms):
    result = {}
    for term in terms:
        for key, value in term.items():
            result[key] = result.get(key, 0) + value
    return {k: v for k, v in result.items() if v}


def scale(q, term):
    return {k: q * v for k, v in term.items() if q * v}


def product(left, right):
    return add(*({(x ^ u, z ^ v): a * b * phase(z, u)}
                 for (x, z), a in left.items() for (u, v), b in right.items()))


def adjoint(a):
    return {(x, z): phase(x, z) * v for (x, z), v in a.items()}


def trace(a):
    return a.get((0, 0), 0)


def plus_expectation(a):
    return sum(c for (_, z), c in a.items() if z == 0)


def words(n, s, t):
    mask = (1 << n) - 1
    core = ((1 << (2 * n)) - 1) << (3 * n)
    z = s | ((s ^ mask) << n) | core | (1 << (5 * n))
    x = t | ((t ^ mask) << (2 * n)) | core | (1 << (5 * n + 1))
    assert x.bit_count() == z.bit_count() == 3 * n + 1
    assert (x & z).bit_count() == 2 * n + (s & t).bit_count()
    return {(0, z): 1}, {(x, 0): 1}


def test_source(n):
    one = {(0, 0): 1}
    half = Q(1, 2)
    N = 1 << n
    yes = 0
    for s in range(N):
        for t in range(N):
            z, x = words(n, s, t)
            assert product(z, z) == product(x, x) == one
            assert adjoint(x) == x and adjoint(z) == z
            sign = phase(s, t)
            zx = product(z, x)
            assert trace(z) == trace(x) == trace(zx) == 0
            assert zx == scale(sign, product(x, z))
            p, q = scale(half, add(one, z)), scale(half, add(one, x))
            f = product(p, q)
            h = add(scale(half, one), scale(-Q(1, 4), add(x, z)))
            assert adjoint(h) == h
            if sign == 1:
                yes += 1
                assert adjoint(f) == product(f, f) == f
                assert trace(f) == Q(1, 4)
                assert product(h, f) == product(f, h) == {}
                assert plus_expectation(f) == half
                # The pure witness P_s |+...+> normalized by sqrt(1/2)
                # is independent of the second input.
                assert plus_expectation(p) == half
                assert plus_expectation(product(p, product(h, p))) == 0
            else:
                # H - I/2 has square I/8 and trace zero, so the two
                # eigenvalues occur with equal multiplicities.
                a = add(h, scale(-half, one))
                assert product(a, a) == scale(Q(1, 8), one) and trace(a) == 0
                assert add(product(z, x), product(x, z)) == {}
    assert 2 * yes == N * (N + 1)
    assert Q(yes, 4 * N * N) == Q(N + 1, 8 * N)
    return yes


def test_walsh(n):
    r = range(1 << n)
    for s in r:
        for t in r:
            dot = sum(phase(s, u) * phase(t, u) for u in r)
            assert dot == (len(r) if s == t else 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for n in range(1, 7):
        count = test_source(n)
        test_walsh(n)
        print(f"n={n} qubits={5*n+2} weight={3*n+1} "
              f"YES={count} NO={4**n-count} common-core={2*n}")
    print("Fixed-weight spectra, joint projectors, pure witnesses and Walsh rows exact.")
