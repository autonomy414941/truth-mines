"""Compute the degree filtration from actual finite cyclic logarithms.

All conductors through k+1 are included, even those whose traces are predicted
to vanish. Elementary column spans are computed before passing to the primitive
projection. Only the Python standard library is used.
"""

from math import comb

from propagation import valuation
from range import Cyclotomic, smith


def tpower(b):
    return [(-1)**(b-i)*comb(b, i) for i in range(b+1)]


def plus(x, y, scale=1):
    out = x+[0]*max(0, len(y)-len(x))
    for i, a in enumerate(y):
        out[i] += scale*a
    return out


class Ring(Cyclotomic):
    def __init__(self, p, s, prec):
        super().__init__(p, s, prec)
        self.width = (self.phi*self.mod**2).bit_length()//8+1
        self.parts = {0: [p]+[0]*(self.phi-1)}

    def mul(self, x, y):
        # Kronecker substitution, with no possible cross-digit carries.
        def pack(v):
            return int.from_bytes(b"".join((a % self.mod).to_bytes(w, "little")
                                            for a in v), "little")
        w = self.width
        size = (2*self.phi-1)*w
        buf = (pack(x)*pack(y)).to_bytes(size, "little")
        return self.reduced([int.from_bytes(buf[i:i+w], "little")
                             for i in range(0, size, w)])

    def over_pi(self, b):
        # Successive exact divisions of p by X-1 modulo Phi, over the integers.
        assert b <= self.phi
        while b not in self.parts:
            j = len(self.parts)
            last = self.parts[j-1]
            q, r = divmod(sum(last), self.p)
            assert r == 0
            v, a = [], 0
            for i in range(self.phi):
                a += (q if i % self.m == 0 else 0)-last[i]
                v.append(a)
            assert v[-1] == -q
            self.parts[j] = v
        return self.parts[b]

    def normalized_factor(self, b, a):
        # (T^b+p*a) divided by T^b or by p*a.
        if b < self.phi:
            return self.reduced(plus([1], self.over_pi(b), a))
        assert b > self.phi
        temp = Cyclotomic(self.p, self.s, self.prec+1).reduced(tpower(b))
        assert all(t % self.p == 0 for t in temp)
        inv = pow(a, -1, self.mod)
        return self.reduced(plus([1], [v//self.p for v in temp], inv))

    def logarithm(self, unit, digits):
        # Direct log for principal units already very close to 1.
        y = plus(unit, [-1])
        if any(a % self.p for a in y):
            # On the larger rings test y^2 directly before using the shorter series.
            if self.s >= 2 and self.phi > 130:
                a = self.power(self.reduced(y), 2)
                close = all(t % self.p == 0 for t in a)
            else:
                close = False
        else:
            close = True
        if close:
            # If y^2 in pO, then v(y^j/j) >= j/2-v_p(j).
            # j >= 3(digits+2) is more than sufficient.
            count = 3*(digits+2)
            ans = [0]*self.phi
            t = self.reduced([1])
            for i in range(1, count):
                t = self.mul(t, y)
                b = self.p**valuation(i, self.p, count)
                assert b*self.p**digits <= self.mod
                if all(a % (b*self.p**digits) == 0 for a in t):
                    continue
                # The test y^2 in pO ensures each term is integral.
                assert all(a % b == 0 for a in t)
                c = (-1)**(i+1)*pow(i//b, -1, self.mod)
                ans = plus(ans, [v//b for v in t], c)
            return ans, 1
        t = self.log_times_power(unit)
        return t, self.p**self.s

    def fourier(self, unit, digits):
        z, den = self.logarithm(unit, digits)
        # Compute the trace at all unit frequencies in one pass.
        short = [0]*self.m
        for i, a in enumerate(z):
            short[i % self.m] += a
        ans = []
        for i in range(self.m*self.p):
            if i % self.p:
                u = (z[i] if i < self.phi else 0)*self.p-short[i % self.m]
                q, r = divmod(u*self.m, den)
                assert r == 0
                ans.append(q % self.p**digits)
        return ans


def scalar_log(p, k):
    # log(1+p)
    return sum((-1)**(i+1)*p**(i-valuation(i, p, k+2))
               * pow(i//p**valuation(i, p, k+2), -1, p**(k+1))
               for i in range(1, 2*(k+1)))


class Test:
    def __init__(self, p, k):
        self.p, self.k = p, k
        self.m, self.e = p**(k-1), (p-1)*p**(k-1)
        self.q = p**(k+1)
        prec = 2*k+7
        assert prec-(k+1)-max(valuation(i, p, prec)
                              for i in range(1, 2*prec)) >= k+1
        self.orders = [Ring(p, s, prec) for s in range(1, k+2)]
        self.units = [i for i in range(p**k) if i % p]

    def evaluate(self, family, origin=0):
        ans = [origin]*self.e
        for ring in self.orders:
            top = [0]*ring.phi
            for unit, scale in family(ring):
                w = ring.fourier(unit, self.k+1)
                if ring.s == self.k+1:
                    top = plus(top, w, scale)
                for j in range(self.e):
                    ans[j] += scale*w[j % len(w)]
            if ring.s == self.k+1:
                assert all(v % self.q == 0 for v in top)
        ans = [v % self.q for v in ans]
        assert all(v % self.p == 0 for v in ans)
        return ans

    def base(self, j, H):
        return self.evaluate(lambda ring: [(ring.normalized(j, H), 1)])

    def pole_pair(self, b):
        def family(r):
            # At each conductor the omitted scalars cancel.
            return [(r.normalized_factor(b, a), s)
                    for a, s in ((1, -2), (2, 1), (pow(2, -1, r.mod), 1))]
        return self.evaluate(family)

    def repeated(self):
        m = self.m

        def family(r):
            if r.m < m:
                return []
            y = r.over_pi(m-1)
            z = plus([-1, 2], y, 2)
            return [(r.reduced(plus(plus(z, y, -1), [0]*m+y)), 1),
                    (r.reduced(z), -1)]
        v = self.evaluate(family)
        part = self.e//self.p
        assert all(v[i] == v[i % part] for i in range(self.e))
        assert all(a % self.p**self.k == 0 for a in v)
        assert sum(u*(a//self.p**self.k)
                   for u, a in zip(self.units, v[:part])) % self.p
        return v

    def constant(self):
        p = self.p
        return self.evaluate(lambda r: [(r.normalized_factor(1, 1+p), 1),
                                        (r.normalized_factor(1, 1), -1)],
                             scalar_log(p, self.k))

    def rank(self, columns, R):
        inv = smith(columns, self.p, self.k+1)
        rank = sum(inv.values())
        d = min(self.e-2, R)
        phi = self.m-self.m//self.p
        assert rank == phi+d-d//self.p, (self.p, self.k, R, rank, inv)
        print(f"p={self.p}, k={self.k}, R={R}: rank={rank}, Smith exponents={dict(inv)}")
        return rank

    def verify(self):
        p, k, m = self.p, self.k, self.m
        if k == 1:
            v = self.constant()
            assert all(a == p for a in v)
            cols = [v]
        else:
            cols = []
            for j in range(1, k):
                for l in range(2, p**j):
                    cols.append(self.base(j, plus([1], tpower(l))))
            for i in range(1, m):
                if i % p:
                    cols.append(self.base(k-1, [0]*i+[1]))
            cols.append(self.repeated())
        ranks = {}
        if k > 1:
            ranks[m] = self.rank(cols, m)
        for b in range(1 if k == 1 else m+1, self.e-1):
            v = self.pole_pair(b)
            cols.append(v)
            if b in (1, m+1, 99, self.e-3, self.e-2):
                ranks[b] = self.rank(cols, b)
        if not ranks:
            ranks[1] = self.rank(cols, 1)
        assert ranks[max(ranks)] == self.e-1
        return ranks


if __name__ == "__main__":
    for p, k in ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 2), (11, 1), (11, 2)):
        rank = Test(p, k).verify()
        if p == 11 and k == 2:
            table = [(p-1)*(p-2+rank[b]) for b in (11, 99, 107, 108)]
            assert table == [290, 1090, 1170, 1180]
            print("p=11, N=3, all directions:", table)
