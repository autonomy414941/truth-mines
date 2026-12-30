"""Exact checks for PENCIL: two tame ends of one smooth hypersurface family.

Requires the adjacent TameCheck.py, using only the Python standard library.
Verifies exponent lattices, layer cancellation, fixed-point character lists,
signed dimension obstructions and independent projective torus point counts.
It does not check a motivic isomorphism, a Galois image or density by sampling.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod

from TameCheck import (brute_profile, character_model, check, divisors, factors,
                       phi, possible, profile, residue)


def pencil_data(a, m):
    L, d = m-1, a+1
    A, M = a**L, a**L+1
    P = M//d
    D = a*P
    gamma = [(-1)**(i+1)*a**(L-1-i) for i in range(L-1)] + [-M, P, A]
    check(P*d == M and len(gamma) == m+1 and sum(gamma) == 0 and gcd(*gamma) == 1)
    check(sum(gamma[:L-1])+P == 1 and P % 2 == 1)
    # Exponent columns from the defining monomials in their actual order.
    cols = [(i, i+1) for i in range(L)]+[(L, L), (L-1, 0)]
    relation = [0]*m
    for g, (i, j) in zip(gamma, cols):
        relation[i] += a*g
        relation[j] += g
    check(not any(relation))
    wt = [(-a)**i for i in range(L)]+[0]
    shifts = [a*wt[i]+wt[j] for i, j in cols]
    check(shifts == [0]*(L-1)+[A, 0, M])
    # Cancellation of U_k's in the weighted simplex formula. One entry
    # for every character of an exact order h, with signed multiplicity.
    pos, neg = [g for g in gamma if g > 0], [-g for g in gamma if g < 0]
    check(len(pos) == m//2+1 and len(neg) == m//2 and sum(pos) == sum(neg))
    T = sum(pos)
    left = Counter(h for k in pos for h in divisors(k) if h != 1)
    right = Counter(h for k in neg for h in divisors(k) if h != 1)
    n_cancel = sum(phi(h)*v for h, v in (left & right).items())
    check(n_cancel == T-len(neg)-D and len(gamma)-1-T+n_cancel == m//2-D)
    check((m//2-D)*D+D*(D-1)//2+D*(D-1)//2 == D*(m-2)//2)
    # The character_model calls also test every divisor type via the
    # Euler characteristic of all the fixed coordinate eigenspaces.
    N, R = character_model(a, m, "C", m)
    Q, S = character_model(a, m, "LL", 1)
    check(N == A and Q == M)
    check(left-right+Counter({1: 1}) == Counter(R) and right-left == Counter(S))
    check(not set(R) & set(S) and ((2 in R) != (2 in S)))
    check((1 in R) and (1 not in S))
    check(sum(phi(h) for h in R) == sum(phi(h) for h in S) == D)
    return D, A, M, R, S, gamma


def sign_test(d, n, extra=None, control=False):
    a, m = d-1, n+2
    D, A, M, R, S, _ = pencil_data(a, m)
    models = [(A, R, residue(A)), (M, S, residue(M))]
    if extra:
        models += [(M, S, residue(M, [extra]))]
    common, log = (1 << ((D+1)//2))-1, []
    for N, keep, b in models:
        blocks = profile(N, keep, b)
        if N < 100000:
            actual = Counter()
            for k, z, count in blocks:
                actual[k, z] += count
            check(sorted(actual.items()) == brute_profile(N, keep, b))
        common &= possible(blocks)
        log.append(f"{b}/{N}:{common.bit_count()}")
    expected = [0, 560, 800] if control else [0, D-2] if d == 3 else [0]
    check(common == sum(1 << (i//2) for i in expected), d, m, common.bit_count())
    if not control:
        if D % 2 == 0:
            common &= ~((1 << 1) | (1 << (D//2-1)))
        check(common == 1)
    print("d", d, "n", n, "D", D, *log, "before planes", expected,
          "NEGATIVE CONTROL" if control else "pass")


def jacobi(q, b):
    check(b % 2 and gcd(q, b) == 1)
    return prod((1 if pow(q, (p-1)//2, p) == 1 else -1)**k for p, k in factors(b))


def permutation_sign(N, orders, b):
    rest = {i for i in range(N) if N//gcd(i, N) in orders}
    cycles, size = 0, len(rest)
    while rest:
        cycles += 1
        x = rest.pop()
        y = (b*x) % N
        while y != x:
            rest.remove(y)
            y = (b*y) % N
    return (-1)**(size-cycles)


def verify_matches(a, m):
    D, A, M, rs, ss, _ = pencil_data(a, m)
    R = [Fraction(i, A) for i in range(A) if A//gcd(i, A) in rs]
    S = [Fraction(i, M) for i in range(M) if M//gcd(i, M) in ss]
    check(len(R) == len(S) == D)
    check((sum(R)-sum(S)) % 1 == Fraction(1, 2))
    pairs = Counter((S[(i-l) % D], -r % 1, (r-S[(i-l) % D]) % 1)
                    for l in range(D) for i, r in enumerate(R) if r)
    check(len(pairs) == D*(D-1))
    for j, h, k in pairs:
        opp = (-j % 1, -h % 1, -k % 1)
        check(j*h*k != 0 and (j+h+k) % 1 == 0)
        check((j, h, k) != opp and pairs[opp] == 1)
    oddN, orders = (A, rs) if a % 2 else (M, ss)
    units = [i for i in range(1, oddN) if gcd(i, oddN) == 1]
    for b in units:
        expected = jacobi(b, a)**(m//2) if a % 2 else jacobi(b, a+1)
        check(permutation_sign(oddN, orders, b) == expected)
    print("d", a+1, "n", m-2, "Jacobi triples", len(pairs),
          "opposite pairs", len(pairs)//2, "permutation signs", len(units))

def weighted_torus(p, gamma):
    # Sum the v_i additively and multiply v_i^gamma_i by convolution.
    counts = {(0, 1): 1}
    for g in gamma:
        nxt = Counter()
        for v in range(1, p):
            w = pow(v, g, p)
            for (s, t), number in counts.items():
                nxt[(s+v) % p, (t*w) % p] += number
        counts = nxt
    check(all(counts[0, t] % (p-1) == 0 for t in range(1, p)))
    return [counts[0, t]//(p-1) for t in range(p)]


def literal_fibers(p, a, m=6):
    D, A, M, R, S, gamma = pencil_data(a, m)
    check(gcd(p, 2*a*M) == 1 and factors(p) == ((p, 1),))
    expected = weighted_torus(p, gamma)
    critical = prod(pow(g, g, p) for g in gamma) % p
    power = [pow(x, a, p) for x in range(p)]
    deriv = [a*pow(x, a-1, p) % p for x in range(p)]
    actual, whole, singular = [0]*p, [0]*p, [0]*p
    inv = [0]+[pow(i, -1, p) for i in range(1, p)]
    L, d = m-1, a+1
    # Literal projective enumeration with the first nonzero entry one.
    for leading in range(m):
        for tail in product(range(p), repeat=L-leading):
            x = (0,)*leading+(1,)+tail
            u = [power[b] for b in x]
            c = u[L-1]*(x[0]+x[L]) % p
            h = (sum(u[i]*x[i+1] for i in range(L-1))+u[L]*x[L]) % p
            if h:
                tt = (-c*inv[h] % p,)
            elif c:
                continue
            else:
                tt = range(1, p)
            for t in tt:
                if not t:
                    continue
                whole[t] += 1
                if all(x):
                    actual[t] += 1
                if (u[L-1]+t*deriv[x[0]]*x[1]) % p:
                    continue
                if (u[L-1]+t*d*u[L]) % p:
                    continue
                if (t*u[L-2]+deriv[x[L-1]]*(x[0]+x[L])) % p:
                    continue
                if all((u[i-1]+deriv[x[i]]*x[i+1]) % p == 0 for i in range(1, L-1)):
                    singular[t] += 1
                    check(all(x) and t == critical and c != 0)
    check(actual == expected and sum(singular) == 1)
    ambient = sum(p**i for i in range(m-1))
    primitive = [whole[t]-ambient if t != critical else None for t in range(1, p)]
    check(all(x is None or abs(x) <= D*p**(m//2-1) for x in primitive))
    print("d", d, "n", m-2, "p", p, "unique node t", critical,
          "torus counts", actual[1:], "primitive traces", primitive)


def main():
    for d, cases in [
        (3, [4, 6, 10, 12, 16, 18, 22]),
        (4, [4, 6, (10, 67), 12]),
        (6, [4, (6, 29)]),
        (8, [(4, 11), (6, 113), (8, 43)]),
        (10, [(4, 5)]),
        (12, [4, 6]),
        (14, [(4, 11), 6]),
        (20, [(4, 2251)]),
        (32, [(4, 21821)]),
    ]:
        for entry in cases:
            n, extra = (entry, None) if isinstance(entry, int) else entry
            sign_test(d, n, extra)
    sign_test(5, 4, control=True)
    for a, m in ((2, 6), (2, 8), (2, 10), (3, 6)):
        verify_matches(a, m)
    for d in (3, 4, 5, 6, 8):
        for p in (5, 7, 11, 13):
            a = d-1
            if gcd(p, 2*a*(a**5+1)) == 1:
                literal_fibers(p, a)


if __name__ == "__main__":
    main()
