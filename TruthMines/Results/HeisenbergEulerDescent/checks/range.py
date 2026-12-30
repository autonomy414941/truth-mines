"""Direct cyclotomic logarithms and Smith images for all layers through a bound."""

from collections import Counter
from math import comb

from propagation import valuation


class Cyclotomic:
    """Power basis mod Phi_(p^s) and p^prec. No logarithmic derivative is used."""

    def __init__(self, p, s, prec):
        self.p = p
        self.s = s
        self.prec = prec
        self.mod = p**prec
        self.m = p**(s-1)
        self.phi = self.m*(p-1)

    def reduced(self, y):
        x = [0]*(self.m*self.p)
        for i, a in enumerate(y):
            x[i % len(x)] += a
        return [(x[i]-x[self.phi+i % self.m]) % self.mod for i in range(self.phi)]

    def mul(self, x, y):
        z = [0]*(2*self.phi-1)
        for i, a in enumerate(x):
            if a:
                for j, b in enumerate(y):
                    z[i+j] += a*b
        return self.reduced(z)

    def power(self, x, n):
        y = self.reduced([1])
        while n:
            if n % 2:
                y = self.mul(y, x)
            x = self.mul(x, x)
            n //= 2
        return y

    def normalized(self, k, H):
        # P=1-X^(p^k)+pH. Remove a factor from the preceding field.
        if self.s <= k:
            return self.reduced(H)
        v = [0]*(self.p*self.m)
        M = self.p**k
        for j in range(self.p-1):
            for i in range(0, self.m, M):
                v[i+j*self.m] = self.p-1-j
        c = self.reduced(v)
        den = self.reduced([1]+[0]*(M-1)+[-1])
        assert self.mul(den, c) == self.reduced([self.p])
        a = self.mul(self.reduced(H), c)
        a[0] = (a[0]+1) % self.mod
        return a

    def log_times_power(self, x):
        # First raise to p^s. Compute the actual logarithm in 1+p O.
        z = self.power(x, self.p**self.s)
        z[0] -= 1
        assert all(a % self.p == 0 for a in z)
        accum = [0]*self.phi
        term = self.reduced([1])
        # Terms of index i >= 2*prec have valuation >= i-v_p(i) >= prec.
        for i in range(1, 2*self.prec):
            term = self.mul(term, z)
            pp = self.p**valuation(i, self.p, self.prec)
            inv = pow(i//pp, -1, self.mod)
            sign = 1 if i % 2 else -1
            for j, c in enumerate(term):
                assert c % pp == 0
                accum[j] = (accum[j]+sign*(c//pp)*inv) % self.mod
        return accum

    def trace_coeff(self, x, u):
        return sum(a*((self.m*self.p)*((i-u) % (self.m*self.p) == 0)
                      - self.m*((i-u) % self.m == 0))
                   for i, a in enumerate(x))


def smith(cols, p, prec):
    """Elementary divisors of the column span modulo p^prec."""
    result = Counter()
    rows = list(map(list, zip(*cols)))
    m = p**prec
    for a in range(min(len(rows), len(cols))):
        v, i, j = min((valuation(rows[i][j], p, prec), i, j)
                      for i in range(a, len(rows)) for j in range(a, len(cols)))
        if v >= prec:
            break
        result[prec-v] += 1
        rows[a], rows[i] = rows[i], rows[a]
        for row in rows:
            row[a], row[j] = row[j], row[a]
        pivot = p**v
        scale = pow(rows[a][a]//pivot, -1, m)
        rows[a] = [c*scale % m for c in rows[a]]
        for i in range(a+1, len(rows)):
            r, rem = divmod(rows[i][a], pivot)
            assert rem == 0
            rows[i] = [(x-r*y) % m for x, y in zip(rows[i], rows[a])]
    return result


def verification(p, r):
    # One central direction and one fixed p-adic order, sampled at all units.
    # Extra precision covers the division by p^s and every denominator i.
    prec = r+max(3, (2*r+2).bit_length())+r
    rings = [Cyclotomic(p, s, prec) for s in range(1, r+1)]
    assert prec-valuation(p**r, p, prec)-max(valuation(i, p, prec)
                                            for i in range(1, 2*prec)) >= r
    units = [i for i in range(p**(r-1)) if i % p]
    cols = []
    for k in range(1, r):
        for degree in range(2, p**k):
            H = [int(i == 0)+(-1)**(degree-i)*comb(degree, i) for i in range(degree+1)]
            F = {u: 0 for u in units}
            for O in rings:
                x = O.normalized(k, H)
                y = O.log_times_power(x)
                for u in units:
                    w = O.trace_coeff(y, u)
                    assert w % p**O.s == 0
                    F[u] += w//p**O.s
            F = {u: x % p**r for u, x in F.items()}
            for level in range(1, r):
                total = 0
                for u in range(1, p**level):
                    if u % p:
                        parent = F[u % p**(level-1)] if level > 1 else 0
                        delta = F[u]-parent
                        assert delta % p**level == 0
                        total += u*(delta//p**level)
                assert total % p == 0
            cols.append([F[u] for u in units])
    actual = smith(cols, p, r)
    target = Counter({r-1: p-2})
    for k in range(2, r):
        target[r-k] = (p-1)**2*p**(k-2)
    assert actual == target, (p, r, actual, target)
    print(f"p={p}, length={r}: {len(cols)} polynomials, log image exponents {dict(actual)}")
    return actual


if __name__ == "__main__":
    for p, N in ((3, 4), (5, 3), (7, 2), (11, 2)):
        aggregate = Counter()
        for r in range(2, N+1):
            aggregate += verification(p, r)
        assert {a: (p-1)*b for a, b in aggregate.items()} == {
            N-k: (p-1)*(p**k-p**(k-1)-1) for k in range(1, N)}
