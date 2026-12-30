#!/usr/bin/env python3
"""Exact checks for Towers. Hilbert Euler sums and truncated Chow arithmetic.

The starting bases are complete intersections in products of projective
spaces, with successive cyclic stages embedded by all weight-b coordinates.
Every arithmetic operation is integral except the small matrix ranks.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, prod


def check(ok):
    if not ok:
        raise ArithmeticError("identity failed")


def binom(n, i):
    return (-1)**i*comb(i-1-n, i) if n < 0 else comb(n, i)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def mul(c, x):
    return tuple(c*a for a in x)


def chow_times(x, y, dims):
    z = defaultdict(int)
    for a, i in x.items():
        for b, j in y.items():
            r = add(a, b)
            if all(u <= d for u, d in zip(r, dims)):
                z[r] += i*j
    return {v: a for v, a in z.items() if a}


def rank(a):
    tab = [list(map(Fraction, v)) for v in a]
    r = 0
    for j in range(len(tab[0])):
        piv = next((s for s in range(r, len(tab)) if tab[s][j]), None)
        if piv is None:
            continue
        tab[r], tab[piv] = tab[piv], tab[r]
        for s in range(r+1, len(tab)):
            if tab[s][j]:
                c = tab[s][j]/tab[r][j]
                tab[s] = [x-c*y for x, y in zip(tab[s], tab[r])]
        r += 1
    return r


class Base:
    def __init__(self, dims, equations=(), embedding=None):
        self.dims = dims
        self.n = sum(dims)-len(equations)
        self.zero = (0,)*len(dims)
        self.H = embedding or (1,)*len(dims)
        self.e = [tuple(int(i == j) for j in range(len(dims))) for i in range(len(dims))]
        self.euler_terms = {self.zero: 1}
        self.total_degree = 1
        self.virtual = list(zip(self.e, (d+1 for d in dims)))+[(self.zero, -len(dims))]
        self.fund = {self.zero: 1}
        for u in equations:
            self.virtual.append((u, -1))
            self.fund = self.times(self.fund, self.linear(u))
            self.shift_sum([self.zero, u], [1, -1])

    def times(self, x, y):
        return chow_times(x, y, self.dims)

    def linear(self, v):
        return {e: c for e, c in zip(self.e, v) if c}

    def shift_sum(self, shifts, coeffs):
        tmp = defaultdict(int)
        for v, c in zip(shifts, coeffs):
            for u, x in self.euler_terms.items():
                tmp[add(u, v)] += x*c
        self.euler_terms = {v: c for v, c in tmp.items() if c}

    def stage(self, k, b):
        """Replace Y by a smooth k-cover and embed with pullback of bH."""
        self.H = mul(b, self.H)
        self.virtual += [(self.H, 1), (mul(k, self.H), -1)]
        self.shift_sum([mul(j, self.H) for j in range(k)], [1]*k)
        self.total_degree *= k

    def c_numbers(self):
        # c(Omega) times [Y] via products of (1-u)^m in the Chow ring.
        current = self.fund
        for u, e in self.virtual:
            line = self.linear(u)
            acc = defaultdict(int)
            q = current
            for j in range(self.n+1):
                c = (-1)**j*binom(e, j)
                for monomial, z in q.items():
                    acc[monomial] += z*c
                q = self.times(q, line)
            current = dict(acc)
        line = self.linear(self.H)
        out = []
        for _ in range(self.n+1):
            out.append(current.get(self.dims, 0)*self.total_degree)
            current = self.times(current, line)
        return out[::-1]

    def rank_and_slope(self, d):
        c = self.c_numbers()
        return (sum(d**(self.n-j)*v for j, v in enumerate(c)),
                sum(d**(self.n-1-j)*v for j, v in enumerate(c[:-1])))

    def log_exteriors(self, d):
        # lambda_z(Omega_Y(log D)) from conormal and residue sequences.
        terms = {(0, self.zero): 1}
        for v, e in self.virtual+[(self.zero, 1), (mul(d, self.H), -1)]:
            tmp = defaultdict(int)
            for (r, u), a in terms.items():
                for j in range(self.n-r+1):
                    c = binom(e, j)
                    if c:
                        tmp[r+j, add(u, mul(j, v))] += c*a
            terms = {v: c for v, c in tmp.items() if c}
        return terms

    def test(self, k, b):
        n, d = self.n, k*b
        D, B = self.rank_and_slope(d)
        terms = self.log_exteriors(d)

        @lru_cache(None)
        def chi(u):
            return sum(c*prod(binom(r-x-y, r) for r, x, y in zip(self.dims, u, v))
                       for v, c in self.euler_terms.items())

        weights = []
        for j in range(1, k):
            row = [0]*(n+1)
            for (r, u), c in terms.items():
                row[r] += (-1)**(n+r)*c*chi(add(u, mul(b*j, self.H)))
            val = sum(r*x for r, x in enumerate(row))
            check(sum(row) == D and 2*val-n*D == -b*B*(2*j-k))
            for m in [n+1, n+3, n+12]:
                length = sum(sum(row[:i+1]) for i in range(m))
                check(m*D-length == val)
            weights.append(val)
        check(all(x+y == n*D for x, y in zip(weights, weights[::-1])))
        return D, B, weights[0], weights[-1]


def orbit_matrix(k, p, scale):
    H = {pow(p, i, k) for i in range(k-1)}
    labels = []
    seen = set()
    for j in range(1, k):
        if j not in seen:
            labels.append(j)
            seen.update(j*h*s % k for h in H for s in (-1, 1))
    # Rows include the old phases, which may be fixed when embeddings vary.
    rows = [[1]+[scale*sum(2*(u*j*h % k)-k for h in H) for j in labels]
            for u in range(1, k)]
    return len(H), rows


def main():
    bases = [
        ("scroll", Base((1, 2), [(1, 1)])),
        ("Segre", Base((1, 3))),
        ("plane pair", Base((2, 2))),
        ("triple", Base((1, 2, 3), [(1, 1, 2), (1, 2, 1)])),
        ("quintic", Base((5,), [(5,)])),
        ("CI 2,3", Base((7,), [(2,), (3,)])),
        ("asymmetric", Base((1, 2, 3), [(2, 2, 1)], (3, 1, 2))),
    ]
    tests = [(3, 1), (5, 2), (7, 1), (7, 11), (11, 3), (17, 1)]
    count = 0
    for name, Y in bases:
        print(name, "Chern numbers", Y.c_numbers())
        for k, b in tests:
            vals = Y.test(k, b)
            if (k, b) == (7, 1) or (name, k, b) == ("scroll", 3, 1):
                print(" k,b,D,B,P1,Plast", k, b, *vals)
            count += k-1
    check(bases[0][1].test(3, 1) == (16, 4, 18, 14))
    # Pullback of the hyperplane for every next embedding is b times the old one.
    Y = Base((1, 3))
    for k, b in [(7, 1), (11, 2), (13, 1), (17, 1)]:
        row = Y.test(k, b)
        print("tower", k, b, "D,B,P1,Plast", *row)
        Y.stage(k, b)
        count += k-1
    print("checked nonzero labels", count)
    multi = []
    for k in (5, 7, 19):
        D, B = Y.rank_and_slope(k)
        h, a = orbit_matrix(k, 11, -B)
        check(h % 2 and rank(a) == 1+(k-1)//(2*h))
        multi.append(a)
        print("p=11 k,h,retained", k, h, len(a[0])-1)
    joint = [[1]+sum((row[1:] for row in rows), []) for rows in product(*multi)]
    check(rank(joint) == len(joint[0]) == 7)
    print("joint rank including constant", rank(joint))
    h, a = orbit_matrix(13, 11, 1)
    check(h % 2 == 0 and rank(a) == 1)
    h, b = orbit_matrix(5, 11, 1)
    dup = [x+y[1:] for x, y in zip(multi[0], b)]
    check(rank(dup) == 3 and len(dup[0]) == 5)
    D, B, p1, p2 = Base((2,)).test(3, 1)
    check((D, B, p1, p2) == (3, 0, 3, 3))
    print("controls: even orbit centered rank 0, repeated 2 of 4, plane k=3 B=0")


if __name__ == "__main__":
    main()
