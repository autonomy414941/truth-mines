"""Verify the finite-difference derivative by direct cyclic summation.

Work in Z_p[pi], pi^d=p, for d=1 and p-1. Take beta=1+pi times a
weight unit, beta'=beta*(1+p^a), and take all conjugates. Trace is d
times the constant coefficient in this power basis.
"""

from math import comb

from propagation import valuation


class Eisenstein:
    def __init__(self, p, d, digits):
        self.p = p
        self.d = d
        self.q = p**digits
        self.one = [1]+[0]*(d-1)

    def scale(self, a, x):
        return [v*a % self.q for v in x]

    def add(self, x, y):
        return [(u+v) % self.q for u, v in zip(x, y)]

    def mul(self, x, y):
        z = [0]*self.d
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[(i+j) % self.d] += a*b*(self.p if i+j >= self.d else 1)
        return self.scale(1, z)

    def power(self, x, n):
        y = self.one
        while n:
            if n % 2:
                y = self.mul(y, x)
            x = self.mul(x, x)
            n //= 2
        return y

    def inverse(self, x):
        y = self.scale(pow(x[0], -1, self.p), self.one)
        t = 1
        while t < self.d*self.q.bit_length():
            y = self.mul(y, self.add(self.scale(2, self.one),
                                     self.scale(-1, self.mul(x, y))))
            t *= 2
        assert self.mul(x, y) == self.one
        return y


def ilog(n, p):
    a = 0
    while n >= p:
        n //= p
        a += 1
    return a


def check(p, d, a, n, u, prec):
    assert a >= 2 and u % p
    g = 0
    while p**g*(p-1) <= d:
        g += 1
    L = g+1
    last = 2*prec
    k = prec+ilog(last, p)
    ring = Eisenstein(p, d, k)
    M = p**k
    wide = Eisenstein(p, d, 2*k+1)
    # The exponent n is a weight shift. Avoid beta=1 in degree one.
    beta = [1, 1]+[0]*(d-2) if d > 1 else [1+p]
    beta = wide.scale(pow(1+p, -n, wide.q), beta)
    big = wide.power(beta, M)
    den = wide.add(wide.one, wide.scale(-1, big))
    # Divide (1-beta^M) by M*pi. One extra digit covers pi^d=p.
    assert den[0] % (M*p) == 0 and all(c % M == 0 for c in den)
    den = [v//M for v in den[1:]]+[den[0]//(M*p)]
    rev = ring.inverse(den)
    factor = ring.mul([0]*(d-1)+[1], rev)  # M*p/(1-beta^M)
    count = (2*k+a-2)//(a-1)
    coeff = [None]
    for i in range(1, count):
        c, r = divmod(p**(i-1)*comb(M, i), M)
        assert r == 0
        coeff.append(ring.scale(c, ring.mul(factor, big)))

    def fourier(v):
        # Scaled power sums p^i H_i as in bounded.py, now over the extension.
        assert v < M and v % p
        w = ring.mul(factor, ring.power(beta, v))
        t = 0
        h = [None]
        for i in range(1, count):
            x = ring.scale(p**(i-1)*comb(v-1, i-1), w)
            for j in range(1, i):
                x = ring.add(x, ring.mul(coeff[j], h[i-j]))
            h.append(x)
            b = valuation(i, p, k)
            t -= p**((a-1)*i-b)*pow(i//p**b, -1, M)*x[0]*d
        # The omitted terms have valuation >= i*(a-1)-v_p(i) >= k.
        return t % M

    S = ring.power(beta, u)[0]*d*(pow(1+p**a, u, M)-1) % M
    s = valuation(S, p, k)
    assert s == a
    J = 0
    while p**(J+1)-1-(J+1) <= s:
        J += 1
    bound = L+s+J+1
    assert bound <= prec
    vals = [fourier(u+j*p**L) for j in range(last+1)]
    minimum = min(valuation(v, p, k) for v in vals)
    assert minimum < bound
    diff = vals
    total = 0
    for r in range(1, last+1):
        diff = [(b-a) % M for a, b in zip(diff, diff[1:])]
        assert valuation(diff[0], p, k) >= min(k, L+r-1)
        b = valuation(r, p, k)
        assert diff[0] % p**b == 0
        total += (-1)**(r-1)*(diff[0]//p**b)*pow(r//p**b, -1, M)
    assert (u*total-p**L*S) % p**prec == 0
    print(f"p={p}, d={d}, weight={n}, u={u}, s={s}: derivative mod p^{prec}, "
          f"failure by {bound}, observed by {minimum+1}")


if __name__ == "__main__":
    for p in (3, 5, 11):
        for d in (1, p-1):
            for n in (0, 7, -13):
                if d == 1 and (1-n) % p == 0:
                    continue
                check(p, d, 2, n, 1+p, 12)
            check(p, d, p+1, 0, 2, p+9)
