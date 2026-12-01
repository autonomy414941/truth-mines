"""Check the computations behind the odd-leaf-count theorem in isolated-leafless-vertex.md.

For a leafless vertex w whose neighbours carry m_v >= 1 leaves each,

    h_w(x) = (1+x) prod_v f_{m_v}(x) - x^K,   f_m = (1+x)^m + x^(m-1),
    K = sum_v (m_v - 1).

With x = 1/(u-1) and q_m(u) = u^m + u - 1, the proof uses

    F(u) = (u-1)^d h_w(1/(u-1)) = u prod_v q_{m_v}(u) - (u-1)^(deg w + 1),
    (u-1) q_m' - q_m = u^(m-1) ((m-1)u - m),
    omega_m = u^m ((m-1)u - m) / q_m,   omega_m' q_m^2 = u^(m-1) B_m,
    B_m = (m-1)u^(m+1) + m(m-1)u^2 - (2m+1)(m-1)u + m^2,
    u(u-1) psi'/psi = sum_v omega_{m_v} - 1,   psi = u prod q / (u-1)^(deg w + 1).

The script checks these identities exactly in PARI, and counts real roots of
h_w with multiplicity:
1. for every multiset of odd leaf counts, h_w has exactly one real root in
   (-1, 0), at most 2T - 1 below -1 (T distinct leaf counts), none in
   [0, oo) or at -1, and fewer real roots than its degree;
2. for every multiset of leaf counts of either parity, h_w has at most
   2T - 1 real roots below -1, and it prints the most real roots in (-1, 0).

    python3 odd_leaf_counts.py
"""
import functools
import itertools
import operator
import random

import cypari2

pari = cypari2.Pari()
x = pari("x")
u = pari("u")


def h(ms):
    product = functools.reduce(operator.mul, [(1 + x) ** m + x ** (m - 1) for m in ms], pari(1))
    return (1 + x) * product - x ** sum(m - 1 for m in ms)


def q(m):
    return u ** m + u - 1


def omega(m):
    return u ** m * ((m - 1) * u - m) / q(m)


def B(m):
    return (m - 1) * u ** (m + 1) + m * (m - 1) * u ** 2 - (2 * m + 1) * (m - 1) * u + m ** 2


def real_roots(p, lo, hi):
    """Real roots of p in the open interval (lo, hi), with multiplicity; None means infinite.

    A root of multiplicity k is a distinct root of each of g_1 = p,
    g_{j+1} = gcd(g_j, g_j'), ..., g_k, so the sum of the distinct counts
    over the g_j counts it k times.
    """
    total, g = 0, p
    while pari.poldegree(g) >= 1:
        n = int(pari.polsturm(g, ["-oo" if lo is None else lo, "+oo" if hi is None else hi]))
        for end in (lo, hi):
            if end is not None and pari.subst(g, x, end) == 0:
                n -= 1
        total += n
        g = pari.gcd(g, pari.deriv(g, x))
    return total


def check_identities(trials=200, seed=1):
    rng = random.Random(seed)
    for m in range(1, 61):
        assert (u - 1) * pari.deriv(q(m), u) - q(m) == u ** (m - 1) * ((m - 1) * u - m)
        assert pari.deriv(omega(m), u) * q(m) ** 2 == u ** (m - 1) * B(m)
    for _ in range(trials):
        ms = [rng.randint(1, 9) for _ in range(rng.randint(2, 5))]
        delta, d = len(ms), 1 + sum(ms)
        P = u * functools.reduce(operator.mul, [q(m) for m in ms], pari(1))
        Q = (u - 1) ** (delta + 1)
        F = (u - 1) ** d * pari.subst(h(ms), x, 1 / (u - 1))
        assert F == P - Q
        psi = P / Q
        assert u * (u - 1) * pari.deriv(psi, u) / psi == sum(omega(m) for m in ms) - 1
    print(f"identities hold for m <= 60 and {trials} random leaf-count vectors")


def check_roots(max_leaves, max_degree):
    odd, either, most_inside = 0, 0, 0
    for delta in range(2, max_degree + 1):
        for ms in itertools.combinations_with_replacement(range(1, max_leaves + 1), delta):
            p = h(ms)
            T = len(set(ms))
            below = real_roots(p, None, -1)
            assert below <= 2 * T - 1, ms
            most_inside = max(most_inside, real_roots(p, -1, 0))
            either += 1
            if all(m % 2 for m in ms):
                inside = real_roots(p, -1, 0)
                assert pari.subst(p, x, -1) != 0 and real_roots(p, -1, None) == inside
                assert inside == 1, ms
                assert below + inside < pari.poldegree(p), ms
                odd += 1
    print(f"odd leaf counts: {odd} vectors, one real root in (-1,0), at most 2T-1 below -1")
    print(f"any leaf counts: {either} vectors, at most 2T-1 real roots below -1, "
          f"at most {most_inside} in (-1,0)")


def main():
    check_identities()
    check_roots(15, 4)
    odd_only = [m for m in range(1, 32, 2)]
    count = 0
    for delta in range(2, 6):
        for ms in itertools.combinations_with_replacement(odd_only, delta):
            p = h(ms)
            T = len(set(ms))
            inside = real_roots(p, -1, 0)
            below = real_roots(p, None, -1)
            assert inside == 1 and below <= 2 * T - 1 and real_roots(p, -1, None) == 1, ms
            count += 1
    print(f"odd leaf counts up to 31 with deg w <= 5: {count} vectors pass")


if __name__ == "__main__":
    main()
