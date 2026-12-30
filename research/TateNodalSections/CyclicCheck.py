"""Exact character counts by homogeneous sum recurrence and cyclic convolution.

No external modules are required. The two coordinates are in the basis
1,z of Z[z]/(z^2-z+1). Cyclic convolution uses the integer radix described
in the certificates note. No evaluations in floating point are used.
"""
from fractions import Fraction as F
from math import isqrt
from MirrorCheck import check, chi
from FullFieldCheck import (Z, ONE, add, mul, scale, conj, value,
                            open_sums, boundary, charlog)

LABELS = dict(V="000000", A="000015", B="000024", C="001122",
              D="000033", H="000222", U="000114", W="000123")
UNIT = [value([int(j == i) for j in range(6)]) for i in range(6)]


def field_logs(p, e):
    """The finite field has elements a+pb coding a+b*sqrt(d) in degree two."""
    check(p > 3 and all(p % k for k in range(2, isqrt(p)+1)))
    check(e in (1, 2) and (p**e - 1) % 6 == 0)
    q = p**e
    d = next(i for i in range(2, p) if chi(i, p) == -1)

    def times(u, v):
        a, b, c, f = u % p, u//p, v % p, v//p
        return (a*c+d*b*f) % p + p*((a*f+b*c) % p)

    for g in range(2, q):
        log, u = [-1]*q, 1
        i = 0
        while log[u] < 0:
            log[u] = i
            u = times(u, g)
            i += 1
        if i == q-1:
            check(u == 1)
            break
    check(sorted(log) == list(range(-1, q-1)))
    ratios = []
    for v in range(1, q):
        a, b = v % p, v//p
        ratios.append((log[v], log[(1-a) % p+p*((-b) % p)]))
    return log, ratios


class Sums:
    """Two product distributions suffice, at target sums zero and one."""
    def __init__(self, p, e):
        self.p, self.q, self.n = p, p**e, p**e-1
        self.log, self.ratios = field_logs(p, e)
        # Each unsigned bin has at most n^5 contributions for length <= 6.
        # Each signed basis coefficient is bounded by the same number.
        self.width = ((self.n**5).bit_length()+2+7)//8
        self.base = 1 << (8*self.width)
        self.mod = (1 << (8*self.width*self.n))-1
        self.pad = (self.mod//(self.base-1))*(self.base//2)
        self._sum = {(): (ONE, Z)}
        self._dist = {(): (ONE, Z)}
        self._kernels = {}
        self._boundary = {}

    def pack(self, digits):
        return tuple(int.from_bytes(b"".join(
            (a[i]+self.base//2).to_bytes(self.width, "little")
            for a in digits), "little") - self.pad for i in range(2))

    def extract(self, poly, j):
        return tuple((((a+self.pad) % self.mod) >> (j*8*self.width)
                     & (self.base-1))-self.base//2 for a in poly)

    def modpair(self, P):
        # Fold base^n back to one before a final bounded reduction.
        return tuple(((x & self.mod) + (x >> (8*self.width*self.n))) % self.mod for x in P)

    def step_kernels(self, k, a, b):
        # Scale a nonzero partial sum y to 1. A new entry x contributes
        # log x + k log y to the product and b log x + a log y to the phase.
        key = k, a, b
        if key not in self._kernels:
            tab = [[Z]*self.n for _ in range(2)]
            for i, j in self.ratios:
                for r, h in ((0, (i+self.n//2) % self.n), (1, j)):
                    if h == -1:
                        continue
                    slot = (i+k*h) % self.n
                    tab[r][slot] = add(tab[r][slot], UNIT[(b*i+a*h) % 6])
            self._kernels[key] = tuple(self.pack(t) for t in tab)
        return self._kernels[key]

    def dist(self, b):
        if b not in self._dist:
            u, v = self.dist(b[:-1])
            c, d = self.step_kernels(len(b)-1, sum(b[:-1]) % 6, b[-1])
            # For r=1, the additional x=1 term has y=0, weight 1.
            self._dist[b] = self.modpair(mul(v, c)), self.modpair(add(u, mul(v, d)))
        return self._dist[b]

    def sums(self, b):
        # The product-free recurrence uses scalars only. The second kernel
        # is a two-character Jacobi sum on the punctured affine line.
        if b not in self._sum:
            u, v = self.sums(b[:-1])
            a, c = sum(b[:-1]) % 6, b[-1]
            row = getattr(self, "_jac", {})
            if (a, c) not in row:
                hist = [0]*6
                for i, j in self.ratios:
                    if j != -1:
                        hist[(c*i+a*j) % 6] += 1
                row[a, c] = value(hist)
            self._jac = row
            k = scale(UNIT[(a*(self.n//2)) % 6], self.n) if (a+c) % 6 == 0 else Z
            self._sum[b] = mul(v, k), add(u, mul(v, row[a, c]))
        return self._sum[b]

    def projective(self, b):
        check(b and sum(b) % 6 == 0)
        v = self.sums(b)[0]
        check(v[0] % self.n == v[1] % self.n == 0)
        return v[0]//self.n, v[1]//self.n

    def boundary(self, b):
        if b not in self._boundary:
            u = Z
            for mask in range(1, 63):
                J = {b[i] for i in range(6) if mask >> i & 1}
                if len(J) == 1:
                    j = J.pop()
                    v = tuple((a-j) % 6 for i, a in enumerate(b) if not (mask >> i & 1))
                    u = add(u, self.projective(v))
            self._boundary[b] = u
        return self._boundary[b]

    def open_total(self, b, t):
        s = (6*t) % self.p
        if not s:
            return self.extract(self.dist(b)[0], 0)
        return self.extract(self.dist(b)[1], (-6*self.log[s]) % self.n)

    def trace(self, name, t):
        b = tuple(map(int, LABELS[name]))
        z = add(self.open_total(b, t), self.boundary(b))
        if name == "V":
            z = add(z, (-sum(self.q**j for j in range(5)), 0))
        v = scale(z, F(1, self.q**2))
        if name not in ("W", "U"):
            check(v[1] == 0, name, t, z)
        return v

    def det0(self, name):
        b = tuple(map(int, LABELS[name]))
        T, D = Z, ONE
        for j in range(6):
            c = tuple((a+j) % 6 for a in b)
            if not all(c):
                continue
            v = scale(self.projective(c), F(1, self.q**2))
            check(mul(v, conj(v)) == ONE)
            T, D = add(T, v), mul(D, v)
        check(T == self.trace(name, 0), name, self.q, T, self.trace(name, 0))
        return D

    def det(self, name, t):
        x = (1 - t**6) % self.p
        check(x != 0)
        sign = (-1)**self.log[x]
        return scale(self.det0(name), sign)


def comparisons():
    for p in (13, 19, 31):
        model = Sums(p, 1)
        log = charlog(p)
        check(all(log[i] == model.log[i] % 6 for i in range(1, p)))
        for name, s in LABELS.items():
            b = tuple(map(int, s))
            direct = open_sums(p, log, b)
            check(model.boundary(b) == boundary(p, log, b))
            for t in range(p):
                check(model.open_total(b, t) == direct[6*t % p], p, name, t)
            model.det0(name)
        print("direct counts matched", p, len(LABELS)*p, "label-parameter pairs")
    model = Sums(5, 2)
    check(model.trace("U", 2) == (F(12,25), 0))
    check(model.trace("V", 2) == (F(-214,625), 0))
    print("extension test at five", model.trace("U", 2)[0], model.trace("V", 2)[0])
    model = Sums(19, 2)
    check(model.trace("V", 2) == (F(174146, 130321), 0))
    print("extension test at nineteen", model.trace("V", 2)[0])


if __name__ == "__main__":
    comparisons()
