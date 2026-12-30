"""Exact graded-ring checks of the exceptional kernel construction.

A monomial is (mask, k), a product on the center times xi^k.
The first 'odd' generators anticommute, the remaining even ones square
to zero. Use Segre pushforward without reducing powers of xi by hand.
The sample parameters test identities of cohomology classes only.
"""

from fractions import Fraction as F
from math import comb


def check(valid):
    if not valid:
        raise ArithmeticError("exceptional construction check failed")


def add(*parts):
    result = {}
    for part in parts:
        for m, a in part.items():
            result[m] = result.get(m, 0) + a
    return {m: a for m, a in result.items() if a}


def times(q, p):
    return {m: q * a for m, a in p.items()} if q else {}


one = {(0, 0): 1}
xi = {(0, 1): 1}


def rank(matrix):
    a = [[F(x) for x in row] for row in matrix]
    n = len(a)
    r = 0
    for col in range(n):
        pivot = next((i for i in range(r, n) if a[i][col]), None)
        if pivot is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        for i in range(r + 1, n):
            if a[i][col]:
                factor = a[i][col] / a[r][col]
                a[i][col:] = [x - factor * y for x, y in zip(a[i][col:], a[r][col:])]
        r += 1
    return r


class Center:
    def __init__(self, elliptic):
        self.odd = 6 if elliptic else 0
        self.d = 6 if elliptic else 5
        self.m = 3 if elliptic else 2
        self.s = self.d - self.m
        self.r = self.d + 1
        self.D = 2 * self.d + 1
        self.full = (1 << (self.d + self.odd // 2)) - 1
        self.h = [{(3 << (2 * i), 0): 1} for i in range(self.odd // 2)]
        self.h += [{(1 << (self.odd + i), 0): 1} for i in range(self.d - self.odd // 2)]
        g = add(*self.h)
        self.H = times(3 if elliptic else 1, g)
        self.ell = 11
        self.T = add(xi, times(self.ell, self.H))
        if elliptic:
            delta = self.mul(*(add(self.h[i + 3], times(-1, self.h[i])) for i in range(3)))
            self.u = {(1 + 4 + 16, 0): 1}
        else:
            delta = add(*(times(F(-1, 2) if i // 2 == j // 2 else F(1, 4),
                                self.mul(*(self.h[k] for k in range(5) if k not in (i, j))))
                          for i in range(4) for j in range(i + 1, 4)))
            self.u = add(self.h[0], self.h[1], times(-1, self.h[2]), times(-1, self.h[3]))
        self.gamma = add(times(F(1, 6), self.power(g, 3)), times(-1, delta))
        check(not self.mul(g, delta))
        check(not self.mul(self.gamma, self.u))
        # s(N) = c(TZ)/(1+H)^(D+1) and c(N) = (1+H)^(D+1)/c(TZ).
        ch = [self.power(self.H, i) for i in range(self.d + 1)]
        segre = add(*(times((-1)**i * comb(self.D + i, i), p) for i, p in enumerate(ch)))
        chern = add(*(times(comb(self.D + 1, i), p) for i, p in enumerate(ch)))
        for h in self.h[self.odd // 2:]:
            segre = self.mul(segre, add(one, times(2, h)))
            chern = self.mul(chern, add(one, times(-2, h)))
        check(self.mul(segre, chern) == one)
        self.segre = [self.piece(segre, 2 * i) for i in range(self.d + 1)]
        self.quot = add(*(self.mul(self.power(xi, self.r - 1 - i), self.piece(chern, 2 * i))
                          for i in range(self.d + 1)))
        check(self.push(self.quot) == one)
        check(all(not self.push(self.mul(self.power(xi, i), self.quot))
                  for i in range(1, self.d + 2)))

    def deg(self, mask):
        return 2 * mask.bit_count() - (mask & ((1 << self.odd) - 1)).bit_count()

    def piece(self, f, degree):
        return {(mask, i): a for (mask, i), a in f.items() if self.deg(mask) + 2*i == degree}

    def mul(self, *parts):
        result = one
        for part in parts:
            out = {}
            for (i, k), a in result.items():
                for (j, l), b in part.items():
                    if i & j:
                        continue
                    sign = (-1)**sum((j & ((1 << u) - 1)).bit_count()
                                     for u in range(self.odd) if i & (1 << u))
                    key = i | j, k + l
                    out[key] = out.get(key, 0) + sign * a * b
            result = {key: x for key, x in out.items() if x}
        return result

    def power(self, a, n):
        check(n >= 0)
        return self.mul(*([a] * n))

    def push(self, f):
        return add(*(self.mul({(m, 0): v}, self.segre[k + 1 - self.r])
                     for (m, k), v in f.items() if 0 <= k + 1 - self.r <= self.d))

    def moments(self, values):
        p = {}
        for j, v in enumerate(values):
            res = add(v, times(-1, self.push(self.mul(p, self.power(self.T, j)))))
            p = add(p, self.mul(self.power(xi, self.r - 1 - j), res))
        for j, v in enumerate(values):
            check(self.push(self.mul(p, self.power(self.T, j))) == v)
        return p

    def basis(self, h, bundle=False):
        powers = range(self.r) if bundle else [0]
        return [{(mask, k): 1} for k in powers for mask in range(self.full + 1)
                if self.deg(mask) + 2 * k == h]

    def integral(self, p):
        return self.push(p).get((self.full, 0), 0)

    def check_forms(self):
        n, lam, ambient = 31, 23, 101
        beta = self.moments([times(F(n**j, j+1), self.mul(self.power(self.H, j), self.gamma))
                             for j in range(self.m + 1)])
        check(all(k >= 2 for m, k in beta))
        c = add({(m, k-1): a for (m, k), a in beta.items()},
                times(lam, self.mul(self.power(self.H, self.s-1), self.quot)))
        check(self.push(c) == times(lam, self.power(self.H, self.s-1)))
        for j in range(self.d+1):
            check(self.push(self.mul(c, xi, self.power(xi, j))) ==
                  self.push(self.mul(beta, self.power(xi, j))))
        # gamma+ = ambient A^t - i_*(C/xi).
        lift = {(m, k-1): a for (m, k), a in c.items()}
        check(all(k >= 0 for m, k in lift))
        jmax = self.m + 2
        observed = []
        for h in range(jmax+1):
            basis = self.basis(h-2, True)
            lr = self.power(self.T, jmax-h)
            weighted = self.mul(beta, lr)
            block = [[-self.integral(self.mul(weighted, v, w)) for w in basis] for v in basis]
            erank = rank(block)
            if h == jmax:
                check(all(not self.integral(self.mul(weighted, self.u, w)) for w in basis))
            if h % 2 == 0:
                a = self.power(self.H, h//2)
                aa = ambient * self.ell**(jmax-h) - self.integral(self.mul(lift, lr, a, a))
                row = [self.integral(self.mul(c, a, lr, w)) for w in basis]
                block = [[aa] + row] + [[b] + r for b, r in zip(row, block)]
                if h == jmax:
                    check(not self.integral(self.mul(c, a, self.u)))
            yrank = rank(block)
            expected = (8 if self.odd else 1) if h == jmax else 0
            check(len(basis) - erank == len(block) - yrank == expected)
            observed.append((len(block), yrank))
        if self.m % 2 == 0:
            k = self.m // 2
            aux = self.moments([times(n**i, self.mul(self.gamma, self.power(self.H, k))
                                      if i == k+2 else self.power(self.H, self.s-2+i))
                                for i in range(self.m+3)])
            check(not self.integral(self.mul(aux, self.power(self.T, k+2), self.u)))
        return observed


def main():
    for elliptic in [False, True]:
        z = Center(elliptic)
        print("Dimension", z.D, "degrees from zero, (size,rank)", z.check_forms())


if __name__ == "__main__":
    main()
