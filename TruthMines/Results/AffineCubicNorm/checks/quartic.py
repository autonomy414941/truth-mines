"""Direct quartic traces and scalar norm preimages in the two delicate cases."""

from itertools import product

from affine import Polys


class Quartic:
    # X^4 + X + b is irreducible at each indicated prime.
    b0 = {2: 1, 3: 2, 5: 4, 7: 1, 11: 2, 13: 1}
    zero = (0, 0, 0, 0)
    one = (1, 0, 0, 0)
    x = (0, 1, 0, 0)

    def __init__(self, p, prec=4):
        self.p, self.mod, self.b = p, p**prec, self.b0[p]
        y = self.x
        assert self.red(self.power(y, p**4)) == self.x
        # gcd(X^(p^2)-X, X^4+X+b)=1 excludes factors of degrees one and two.
        h = self.add(self.power(y, p**2), self.scale(-1, y))
        assert self.red(self.power(h, p**4-1)) == self.one
        y = self.power(y, p)
        for _ in range((prec-1).bit_length()):
            f = self.add(self.power(y, 4), y, self.num(self.b))
            df = self.add(self.one, self.scale(4, self.power(y, 3)))
            y = self.add(y, self.scale(-1, self.mul(f, self.inv(df))))
        assert self.add(self.power(y, 4), y, self.num(self.b)) == self.zero
        self.basis = [self.power(y, i) for i in range(4)]
        self.orig = [self.power(self.x, i) for i in range(4)]
        assert self.frob(self.frob(self.frob(y))) == self.x
        assert self.invariants(self.x)[:3] == (0, 0, self.mod-1)
        w = next(z for z in self.orig if self.tr(z) % p)
        self.section = self.scale(pow(self.tr(w), -1, self.mod), w)

    def num(self, i):
        return (i % self.mod, 0, 0, 0)

    def scalar(self, x):
        assert x[1:] == (0, 0, 0)
        return x[0]

    def red(self, x):
        return tuple(a % self.p for a in x)

    def scale(self, a, x):
        return tuple(a*v % self.mod for v in x)

    def add(self, *args):
        return tuple(sum(z) % self.mod for z in zip(*args))

    def mul(self, x, y):
        z = [0]*7
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[i+j] += a*b
        for i in range(6, 3, -1):
            z[i-4] -= z[i]*self.b
            z[i-3] -= z[i]
        return tuple(a % self.mod for a in z[:4])

    def power(self, x, n):
        y = self.one
        while n:
            if n % 2:
                y = self.mul(y, x)
            x = self.mul(x, x)
            n //= 2
        return y

    def inv(self, x):
        y = self.power(x, (self.p**4-1)*(self.mod//self.p)-1)
        assert self.mul(x, y) == self.one
        return y

    def frob(self, x):
        return tuple(sum(a*b for a, b in zip(x, row)) % self.mod
                     for row in zip(*self.basis))

    def tr(self, x):
        return (4*x[0]-3*x[3]) % self.mod

    def invariants(self, x):
        c = [self.one, self.zero, self.zero, self.zero, self.zero]
        for _ in range(4):
            for i in range(4, 0, -1):
                c[i] = self.add(c[i], self.mul(c[i-1], x))
            x = self.frob(x)
        return tuple(self.scalar(a) for a in c[1:])

    def dual(self, y):
        for z in self.orig:
            u = self.add(z, self.scale(-self.tr(z), self.section))
            a = self.tr(self.mul(u, y))
            if a % self.p:
                w = self.scale(pow(a, -1, self.mod), u)
                assert self.tr(w) == 0 and self.tr(self.mul(w, y)) == 1
                return w
        raise AssertionError("scalar residual coefficient")


class Series(Polys):
    def prod(self, *args):
        w = self.term()
        for z in args:
            w = self.mul(w, z)
        return w

    def inverse(self, u):
        v = self.term(0, self.R.inv(u[0]))
        for _ in range(self.length.bit_length()):
            v = self.mul(v, self.add(self.scale(2, self.term()),
                                     self.scale(-1, self.mul(u, v))))
        assert self.mul(u, v) == self.term()
        return v

    def conjugates(self, u):
        v = self.frob(u)
        w = self.frob(v)
        return [u, v, w, self.frob(w)]

    def norm(self, u):
        return self.prod(*self.conjugates(u))

    def elementary2(self, u):
        c = self.conjugates(u)
        return self.add(*(self.mul(c[i], c[j]) for i in range(4) for j in range(i)))

    def trace(self, u):
        return self.add(*(self.term(i, self.R.num(self.R.tr(x))) for i, x in u.items()))

    def unit_norm(self, v):
        # Construct the unit factor too. First lift the constant, then the T-digits.
        r, p = self.R, self.R.p
        c = r.scalar(v[0])
        assert c % p
        target = c % p
        if target == 1:
            a = r.one
        else:
            a = next(x for x in product(range(p), repeat=4)
                     if r.red(r.power(x, (p**4-1)//(p-1))) == r.num(target))
        for j in range(1, 4):
            current = r.invariants(a)[3]
            b = (c*pow(current, -1, r.mod)-1) % r.mod
            assert b % p**j == 0
            a = r.mul(a, r.add(r.one, r.scale(b, r.section)))
        assert r.invariants(a)[3] == c
        z = self.term(0, a)
        for i in range(1, self.length):
            diff = self.add(v, self.scale(-1, self.norm(z)))
            assert all(j >= i for j in diff)
            if i in diff:
                b = r.scalar(diff[i])*pow(c, -1, r.mod) % r.mod
                z = self.add(z, self.term(i, r.mul(a, r.scale(b, r.section))))
        assert self.norm(z) == v
        return z

    def twisted(self, w):
        def matmul(x, y):
            return [[self.add(*(self.mul(x[i][k], y[k][j]) for k in range(len(x))))
                     for j in range(len(x))] for i in range(len(x))]
        z = w
        for _ in range(3):
            w = [[self.frob(v) for v in row] for row in w]
            z = matmul(z, w)
        ans = self.add(*(z[i][i] for i in range(len(w))))
        assert all(self.R.scalar(x) for x in ans.values())
        return ans

    def block(self, a, l, h, r, s, K):
        p = self.R.p
        w = [[self.add(self.mul(h, self.term(l)), self.scale(p, r)), h],
             [self.add(self.mul(self.scale(p, s), self.term(l)), K), self.scale(p, s)]]
        assert not self.determinant(w)
        assert min(i for row in w for v in row for i, c in v.items()
                   if any(t % p for t in c)) == a
        self.w = w
        return self.twisted(w)

    def residue(self, f, power, order):
        z = {}
        for i, x in f.items():
            assert i >= order
            t, rem = divmod(self.R.scalar(x), self.R.p**power)
            assert rem == 0
            z[i-order] = self.R.num(t)
        return z


def compare_blocks(t, u):
    # Lift the matrix entries to precision p^8, compute z exactly there,
    # and compare deleted determinants in the moving orbit. The lifts of
    # W modulo p^4 have no effect on the formula being checked.
    p = t.R.p
    wide = Series(Quartic(p, 8), t.length)
    w = t.w
    D = [[w[1][1], wide.scale(-1, w[0][1])],
         [wide.scale(-1, w[1][0]), w[0][0]]]
    z = wide.determinant(D)
    full = [[{} for _ in range(8)] for _ in range(8)]
    single = [[{} for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for a, b in product(range(2), repeat=2):
            full[2*i+a][2*i+b] = D[a][b]
        for a in range(2):
            full[2*i+a][2*((i+1) % 4)+a] = wide.term(0, wide.R.num(p))
        single[i][i] = z
        single[i][(i+1) % 4] = wide.scale(p, u)
        D = [[wide.frob(y) for y in row] for row in D]
        u = wide.frob(u)
        z = wide.frob(z)
    a = wide.determinant(full)
    assert a and a == wide.determinant(single)


def isotropic(ring, a, c):
    # An integral pivot with a p^2 perturbation. The trace really needs
    # a p^3 correction below the freedom supplied by a scalar trace.
    p, l, theta = ring.p, a-c, ring.x
    d = a+l
    t = Series(ring, 4*d+1)
    diff = ring.add(ring.frob(theta), ring.scale(-1, theta))
    g = next(y for y in ring.orig if ring.tr(ring.mul(y, diff)) % p)
    h = t.add(t.term(a), t.term(0, ring.scale(p*p, theta)))
    r = t.term(c, g)
    s = t.add(t.scale(-1, t.conjugates(r)[3]), t.term(l, ring.scale(-p, theta)))
    K = t.scale(p*p, {i-a: x for i, x in t.mul(r, s).items()})
    K = t.add(K, t.term(t.length-a, ring.num(-1)),
              t.term(t.length-2*a, ring.scale(p*p, theta)))
    q = t.block(a, l, h, r, s, K)
    residual = t.residue(t.add(q, t.scale(-1, t.term(4*d))), 3, 2*d+a)
    assert 0 in residual
    y = ring.x
    z = t.add(t.term(d), t.term(a, ring.scale(p, y)))
    needed = t.residue(t.add(q, t.scale(-1, t.norm(z))), 3, 2*d+a)
    z = t.add(z, t.scale(ring.scale(-p*p, ring.dual(y)), needed))
    assert t.norm(z) == q
    compare_blocks(t, z)
    print(f"p={p}, length={t.length}: isotropic adjustment at T^{2*d+a}")


def short_pivot(ring):
    # Here x=0, a=6, b=c=4 and lambda=20. The minor bound holds
    # by cancellation against the T^lambda term, not modulo p^4 alone.
    p, a, b = ring.p, 6, 4
    t = Series(ring, 20)
    h = t.add(t.term(a), t.term(0, ring.num(p)))
    x = ring.power(ring.x, 3) if p == 2 else ring.x
    r = t.term(b, x)
    s = t.scale(-1, r)
    K = t.mul(t.mul(r, r), t.add(t.term(a), t.term(0, ring.num(-p))))
    q = t.block(a, 0, h, r, s, K)
    err = t.residue(t.add(q, t.scale(-1, t.norm(h))), 3, 14)
    assert err
    if p == 2:
        v = t.residue(q, 3, 12)
        z = t.add(t.term(12), t.term(0, ring.scale(2, ring.x)))
    elif p == 3:
        v = t.term()
        z = h
        for j in range(2, 8):
            target = t.residue(t.add(q, t.scale(-1, t.mul(v, t.norm(z)))), 3, 2*a+j)
            c = target.get(0, ring.zero)
            factor = t.add(t.term(), t.term(a+j, c))
            C = {}
            for i, value in t.add(z, t.scale(-1, h)).items():
                assert all(n % 9 == 0 for n in value)
                C[i] = tuple(n//9 for n in value)
            delta = t.add(t.term(j, ring.scale(6, c)), t.mul(t.term(a+j, c), t.trace(C)))
            correction = t.scale(ring.scale(-9, ring.section), t.mul(t.inverse(factor), delta))
            z = t.add(z, correction)
            v = t.mul(v, factor)
    else:
        v = t.scale(2, t.term())
        y = next(y for y in product(range(p), repeat=4)
                 if ring.tr(y) % p == 2 and
                 tuple(a % p for a in ring.invariants(y)[:3]) == (2, 3, 2))
        y = ring.add(y, ring.scale(2-ring.tr(y), ring.section))
        z = t.add(t.term(a), t.term(0, ring.scale(p, y)))
        delta = t.residue(t.add(q, t.scale(-1, t.mul(v, t.norm(z)))), 3, 2*a)
        dual = ring.scale(-p*p*pow(2, -1, ring.mod), ring.dual(y))
        z = t.add(z, t.scale(dual, delta))
    assert t.mul(v, t.norm(z)) == q
    u = t.mul(t.unit_norm(v), z)
    assert t.norm(u) == q
    compare_blocks(t, u)
    print(f"p={p}, length=20: short pivot, correction powers {sorted(err)}")


if __name__ == "__main__":
    for prime in Quartic.b0:
        ring = Quartic(prime)
        isotropic(ring, 4, 2)
        isotropic(ring, 5, 3)
        short_pivot(ring)
