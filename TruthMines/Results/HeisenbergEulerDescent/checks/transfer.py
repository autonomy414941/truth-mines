"""Finite group and Jacobi-sum checks for Theorems 3 and 4 (standard library)."""

from itertools import combinations, permutations, product
from math import factorial


def permutation(n, *cycles):
    g = list(range(n))
    for cycle in cycles:
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            g[i - 1] = j - 1
    return bytes(g)


def compose(g, h):
    return bytes(g[i] for i in h)


def inverse(g):
    return bytes(g.index(i) for i in range(len(g)))


def conjugate(g, x):
    return compose(compose(g, x), inverse(g))


def centralizer(group, generators):
    return [g for g in group if all(compose(g, x) == compose(x, g) for x in generators)]


def closure(gens, bound):
    todo = [permutation(len(gens[0]))]
    seen = set(todo)
    for x in todo:
        for y in gens:
            xy = compose(x, y)
            if xy not in seen:
                seen.add(xy)
                todo.append(xy)
                assert len(todo) <= bound
    return seen


def mathieu():
    gens = [
        permutation(12, tuple(range(1, 12))),
        permutation(12, (3, 7, 11, 8), (4, 10, 5, 6)),
        permutation(12, (1, 12), (2, 11), (3, 6), (4, 8), (5, 9), (7, 10)),
    ]
    G = closure(gens, 95040)
    assert len(G) == len({g[:5] for g in G}) == factorial(12) // factorial(7) == 95040
    x = permutation(12, (1, 12, 2), (3, 7, 11), (4, 9, 6), (5, 10, 8))
    y = permutation(12, (1, 12, 2), (3, 11, 8), (4, 6, 7), (5, 9, 10))
    z = compose(compose(x, y), inverse(compose(y, x)))
    P = closure([x, y], 27)
    assert len(P) == 27 and P < G and len(G) % 81 != 0
    assert all(compose(g, compose(g, g)) == permutation(12) for g in P)
    N = [g for g in G if conjugate(g, x) in P and conjugate(g, y) in P]
    C = centralizer(N, [x, y])
    assert len(N) == 108 and len(C) == 3 and z in C and z != permutation(12)
    assert sum(conjugate(g, z) == inverse(z) for g in N) == 54
    print("M12: sharply 5-transitive, Sylow 27, centralizer 3, normalizer 108, inverters 54")


def even(g):
    return sum(x > y for x, y in combinations(g, 2)) % 2 == 0


def alternating():
    G = [bytes(g) for g in permutations(range(7)) if even(g)]
    one = permutation(7)
    assert len(G) == 2520
    involutions = [g for g in G if g != one and compose(g, g) == one]
    assert len(involutions) == 105 and all(sum(g[i] == i for i in range(7)) == 3
                                         for g in involutions)
    V = {frozenset([one, x, y, compose(x, y)]) for x, y in combinations(involutions, 2)
         if compose(x, y) == compose(y, x)}
    types = {}
    for H in V:
        fixed = sum(all(g[i] == i for g in H) for i in range(7))
        key = (fixed, len(centralizer(G, H)))
        types[key] = types.get(key, 0) + 1
    assert types == {(3, 12): 35, (1, 4): 105}
    c = permutation(7, (5, 6, 7))
    N = [g for g in G if conjugate(g, c) in (c, inverse(c))]
    assert len(N) == 72 and sum(conjugate(g, c) == inverse(c) for g in N) == 36
    a = permutation(7, (1, 2, 3, 4), (5, 6))
    assert len(centralizer(G, [a])) == 4
    print("A7: Klein groups by (fixed letters, centralizer order)", types)
    print("3-cycle subgroup normalizer 72, with 36 inverters")


def quaternion():
    # Check the constant-coefficient parity formula using the actual traces
    # and norms of A(w), B(w), w^4=-1. For determinants modulo (8,4) on
    # the specified coordinates, every coefficient of A,B can be reduced mod 2.
    def evaluate(a):
        # i = w^2. Store the norm's two coordinates on 1, sqrt(2).
        u = a[0] - a[2] + a[4] - a[6]
        v = a[1] - a[3] + a[5] - a[7]
        r, s, t, h = (a[i] - a[i + 4] for i in range(4))
        n0 = r * r + s * s + t * t + h * h
        n1 = r * s + s * t + t * h - h * r
        # Tr((w^2-1)A(w)) = -2(r+t) - 2s sqrt(2).
        return u, u * u + v * v, n0, n1, -2 * (r + t), -2 * s

    data = [evaluate(a) for a in product(range(2), repeat=8)]
    distribution = {}
    for (u, ni, n0, n1, tr0, tr1), (_, mi, m0, m1, _, _) in product(data, repeat=2):
        t = (1 - 4 * u + 4 * (ni - mi)) % 8
        s0 = (1 + tr0 + 2 * (n0 + m0)) % 4
        s1 = (tr1 + 2 * (n1 + m1)) % 4
        assert t % 4 == 1 and s0 % 2 == 1 and s1 % 2 == 0
        assert (s0 - 1) // 2 == (t - 1) // 4
        distribution[t, s0, s1] = distribution.get((t, s0, s1), 0) + 1
    assert set(distribution) == {(1, 1, 0), (1, 1, 2), (5, 3, 0), (5, 3, 2)}
    print("Q16: 65536 parity inputs, allowed (t mod 8, s0 mod 4, s1 mod 4)", sorted(distribution))


# Exact Z[zeta_7] via cyclic convolution on seven coefficients, then
# subtraction of the last coefficient times 1+z+...+z^6.
def cyclo(f):
    return tuple(x - f[-1] for x in f)


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def times(x, y):
    return cyclo([sum(x[j] * y[(i - j) % 7] for j in range(7)) for i in range(7)])


def conjugate7(x, k):
    return cyclo([x[(i * pow(k, -1, 7)) % 7] for i in range(7)])


def minus(x):
    return tuple(-a for a in x)


def minus_jacobi(q, k):
    # Count u(1-u) directly in the seven multiplicative cosets of seventh powers.
    assert all(q % d for d in range(2, q)) and q % 7 == 1
    assert len({pow(3, i, q) for i in range(q - 1)}) == q - 1
    roots = [pow(3, (q - 1) * i // 7, q) for i in range(7)]
    counts = [0] * 7
    for u in range(2, q):
        a = pow(u * (1 - u), (q - 1) // 7, q)
        counts[k * roots.index(a) % 7] -= 1
    return cyclo(counts)


def fermat_factor(q, k, expected):
    one = (1,) + (0,) * 6
    zero = (0,) * 7
    alpha = minus_jacobi(q, k)
    assert alpha[:6] == expected
    assert times(alpha, conjugate7(alpha, -1)) == (q,) + (0,) * 6
    poly = [one]
    for i in (1, 2, 4):
        r = minus_jacobi(q, i * k)
        assert r == conjugate7(alpha, i)
        r2 = times(r, r)
        fifth = times(r, times(r2, r2))
        poly = [plus(a, minus(times(fifth, b))) for a, b in zip(poly + [zero], [zero] + poly)]
    assert all(conjugate7(x, 2) == x for x in poly)
    # Polarization gives P(X) = (-prod eigenvalues) X^3 P^bar(1/(q^5 X)).
    for i in range(4):
        assert times(poly[3], conjugate7(poly[3 - i], -1)) == tuple(
            q ** (5 * (3 - i)) * a for a in poly[i])
    assert all(x[1] == x[2] == x[4] and x[3] == x[5] == x[6] == 0 for x in poly)
    # theta^2 + theta + 2 = 0 and theta = 1 mod 4 at the chosen completion.
    P = [(x[0] + x[1]) % 4 for x in poly]
    print(f"q = {q}, k = {k}, -J = {alpha[:6]}, P mod 4 = {P}")
    return P


def cyclic(a, b, modulus, degree=6):
    out = [0] * degree
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i + j) % degree] += x * y
    return [x % modulus for x in out]


def fermat():
    a = fermat_factor(127, 1, (-6, 0, -6, -3, -4, 6))
    b = fermat_factor(43, 3, (-3, -1, -3, -1, -7, -5))
    assert a == [1, 1, 0, 3] and b == [1, 1, 0, 1]
    assert all(q % 4 == 3 for q in (43, 127))
    for sign in (1, -1):
        P, Q = [[v * sign**i % 4 for i, v in enumerate(poly)] for poly in (a, b)]
        # Verify the unique quotient in (Z/4)[X]/(X^6-1).
        ratios = [r for r in product(range(4), repeat=6) if cyclic(r, Q, 4) == P + [0, 0]]
        assert ratios == [(1, 2, 2, 0, 2, 0)]
        # Norm of P(w) in Z/4[w]/(w^4+1), w an eighth root.
        norm = cyclic(P, [P[0], 0, 0, 0, 0, P[3], P[2], P[1]], 4, 8)
        norm = [(x - y) % 4 for x, y in zip(norm[:4], norm[4:])]
        assert norm[0] == 3 and norm[2] == 0 and norm[1] == -norm[3] % 4
        assert norm[1] % 2 == 0
    # A+A^2+B^2 at c^3=1. Check both components and the trace via cyclic convolution.
    A, B = [0, 1, 1], [0, 1, 0]
    obs = [(x + y + z) % 2 for x, y, z in zip(A, cyclic(A, A, 2, 3), cyclic(B, B, 2, 3))]
    assert obs == [0, 0, 1]  # c^2 -> (1,omega^2)
    assert (obs[1] + obs[2]) % 2 == 1
    print("Euler ratio gives (1, omega^2) of trace 1. The separate norm has constant 3 mod 4.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    mathieu()
    alternating()
    quaternion()
    fermat()
