#!/usr/bin/env python3
"""Exact stress tests for the Hermitian inertia calculation.

Elements of F_(p^r) are polynomials in a primitive root, digits low first.
The power table itself verifies that the specified polynomials give fields.
This checks finite identities, not the comparison or specialization theorems.
"""
from itertools import product
from fractions import Fraction
from math import gcd, comb


def check(ok):
    if not ok:
        raise ArithmeticError("identity failed")


MOD = {(2, 4): 3, (2, 6): 3, (2, 8): 29, (2, 10): 9, (2, 12): 83,
       (2, 14): 43, (2, 16): 45, (3, 4): 5, (3, 6): 5, (3, 8): 29,
       (3, 10): 32, (5, 4): 37, (5, 6): 7, (7, 4): 75, (11, 4): 13}


class Field:
    def __init__(self, p, r):
        self.p, self.r = p, r
        self.Q = p**r
        self.L = self.Q-1
        self.exp = []
        self.log = [-1]*self.Q
        neg = [0]*self.Q
        for i in range(1, self.Q):
            neg[i] = p*neg[i//p] + (-i) % p
        self.neg = neg
        red = MOD[p, r]
        m = p**(r-1)
        back = [0]
        for i in range(1, p):
            back.append(self.add(back[-1], neg[red]))
        x = 1
        for i in range(self.L):
            check(x and self.log[x] == -1)
            self.exp.append(x)
            self.log[x] = i
            x = self.add(x % m*p, back[x//m])
        check(x == 1 and min(self.log[1:]) == 0)

    def add(self, x, y):
        if self.p == 2:
            return x ^ y
        t, m, p = 0, 1, self.p
        while x or y:
            t += (x % p+y % p) % p*m
            m *= p
            x //= p
            y //= p
        return t

    def sub(self, x, y):
        return self.add(x, self.neg[y])

    def mul(self, x, y):
        return self.exp[(self.log[x]+self.log[y]) % self.L] if x and y else 0

    def power(self, x, e):
        return self.exp[(e*self.log[x]) % self.L] if x else 0

    def trace(self, x, q, d):
        t = 0
        for _ in range(d):
            t = self.add(t, x)
            x = self.power(x, q)
        return t


def rank(rows, p):
    a = [list(x) for x in rows]
    i = 0
    for j in range(len(a[0])):
        pivot = next((k for k in range(i, len(a)) if a[k][j] % p), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        h = pow(a[i][j], -1, p)
        for k in range(i+1, len(a)):
            if a[k][j] % p:
                m = a[k][j]*h % p
                a[k] = [(x-m*y) % p for x, y in zip(a[k], a[i])]
        i += 1
    return i


def check_fields(p, a, s):
    q, r = p**a, 2*a*s
    K = Field(p, r)
    Q, L = K.Q, K.L
    mul, sub, pw, add = K.mul, K.sub, K.power, K.add
    check(Q == q**(2*s))
    # Pick one representative for each projective class and each additive
    # character of the trace-zero subgroup in the quadratic subfield.
    reps = K.exp[:L//(q*q-1)]
    quad = [0]+K.exp[::L//(q*q-1)]
    traceform = {sub(x, pw(x, q)): x for x in quad}
    check(len(quad) == q*q and len(traceform) == q)
    traceform.pop(0)
    check(all(pw(t, q) == K.neg[t] for t in traceform))
    basis = [p**i for i in range(r)]
    vals, forms, images = set(), set(), set()
    ztrace = {y: K.trace(y, p, 2*a) for y in quad}
    check(all(w < p for w in ztrace.values()))
    for w in reps:
        y = [pw(w, q**(2*i)) for i in range(s)]
        check(all(pw(y[i], q*q) == y[(i+1) % s] for i in range(s)))
        vs = [K.trace(mul(w, b), q*q, s) for b in basis]
        comm = [[sub(mul(x, pw(z, q)), mul(z, pw(x, q))) for z in vs] for x in vs]
        actual = []
        for b in basis:
            t = 0
            for i, u in enumerate(y):
                # Actual cyclic two-diagonal translation in A.
                shift = sub(mul(pw(b, q**(2*i)), u),
                            mul(pw(b, q**(2*i+1)), y[(i+1) % s]))
                t = add(t, mul(pw(u, q), shift))
            actual.append(t)
        for c, rho in traceform.items():
            lam = mul(c, pw(w, q+1))
            vals.add(lam)
            row = tuple(ztrace[mul(rho, v)] for v in actual)
            images.add(row)
            check(row == tuple(K.trace(mul(lam, b), p, r) for b in basis))
            form = [[ztrace[mul(rho, v)] for v in line] for line in comm]
            check(all(not form[i][i] for i in range(r)))
            check(rank(form, p) == 2*a)
            flat = bytes(x for line in form for x in line)
            forms.add(flat)
    N = L//(q+1)
    check(len(forms) == len(vals) == len(images) == N)
    # A primitive tame lift gives one cycle. Replacing it by a suitable
    # non-generator yields several orbits.
    t = next(iter(vals))
    check({mul(t, K.exp[i*(q+1)]) for i in range(N)} == vals)
    prime = next(i for i in range(2, N+1) if N % i == 0)
    short = {mul(t, K.exp[(i*(q+1)*prime) % L]) for i in range(N)}
    check(len(short)*prime == N)
    check((-1)**(N-1) == (-1 if q % 2 else 1))
    check(N+1 == (q**(2*s)+q)//(q+1))
    check(q*N == (q**(2*s+1)-q)//(q+1))
    print("p,a,s,Q,characters,odd rank,radical codim", p, a, s, Q, N, q*N, 2*a)


def check_center(p, a, s):
    # The commutators span all skew-Hermitian matrices in standard coordinates.
    # Work over the quadratic subfield inside the available extension of p.
    q = p**a
    K = Field(p, 2*a*s)
    ext = K.exp[::K.L//(q*q-1)]
    basis = ext[:2*a]
    unit = [tuple(x*int(i == j) for i in range(s)) for j in range(s) for x in basis]
    vectors = []
    for u in unit:
        for v in unit:
            m = [[K.sub(K.mul(K.power(u[i], q), v[j]),
                        K.mul(K.power(v[i], q), u[j])) for j in range(s)] for i in range(s)]
            check(all(m[i][j] == K.neg[K.power(m[j][i], q)]
                      for i in range(s) for j in range(s)))
            vectors.append([x//(p**t) % p for row in m for x in row for t in range(K.r)])
    check(rank(vectors, p) == s*s*a)


def bounds():
    cnt = 0
    for p, a, s in product((2, 3, 5, 7, 11, 13, 17, 19), range(1, 7), range(2, 21)):
        q = p**a
        Q, L = q**(2*s), q**(2*s)-1
        check(gcd(q+1, Q) == 1)
        check(Fraction((q+1)**2, q) < L and (q+1)*q**(2*s-2) < L)
        check(Fraction(q+1, q**3) <= Fraction(1, q))
        check(q**(2*s)-1 == L)
        check((L//(q+1))*q == (q**(2*s+1)-q)//(q+1))
        check(next(j for j in range(1, 2*a+1) if pow(p, j, q+1) == 1) == 2*a)
        cnt += 1
    for q in [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 25, 27, 32, 49, 64, 81, 121, 125]:
        p = next(i for i in range(2, q+1) if q % i == 0)
        check(all(comb(q, j) % p == 0 for j in range(1, q)))
    # Negative control when q is not a prime power of the residue prime.
    check(comb(6, 2) % 2 and comb(6, 3) % 3)
    print("valuation and order grids", cnt)


def main():
    bounds()
    for p, a, s in [(2, 1, 2), (2, 1, 3), (2, 1, 5), (2, 2, 2), (2, 2, 3),
                    (2, 2, 4), (2, 3, 2), (3, 1, 2), (3, 1, 3), (3, 2, 2),
                    (5, 1, 2), (5, 1, 3), (7, 1, 2), (11, 1, 2)]:
        check_fields(p, a, s)
        check_center(p, a, s)
    print("commutators span each tested skew-Hermitian center")


if __name__ == "__main__":
    main()
