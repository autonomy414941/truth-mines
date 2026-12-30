"""Dense guard tests. Integer arithmetic throughout, including the error test."""
from collections import Counter
from math import comb
from random import Random

from check import require, v2
from check_guards import Guarded, affine_cells, columns, degree, walsh


def active(d, z):
    return d <= z.bit_count() < 2*d-1


class DenseGuard(Guarded):
    """Each edge of a degree-raising step reads a primary guard directly."""

    def __init__(self, m, d):
        super().__init__(m, 2*d-1)
        self.d = d
        self.zero = self.xor(self.one, self.one)
        self.mask = [k for k in range(d, self.g+1)
                     if sum(comb(k, j) for j in range(d, min(k+1, self.g))) % 2]

    def guard(self, u):
        row = [u]
        for idx in range(self.g):
            old = row
            row = [u]
            for j in range(1, idx+2):
                a = self.raw("*", old[j-1], self.m+idx)
                row.append(self.xor(old[j], a) if j <= idx else a)
        v = self.zero
        for k in self.mask:
            v = self.xor(v, row[k])
        return v


def guard_truth():
    for d in range(2, 7):
        net = DenseGuard(1, d)
        net.guard(0)
        table = net.evaluate({})[0]
        require(all(v == 2*active(d, z) for z, v in enumerate(affine_cells(1, net.g, table))))
        require(table.bit_count() == (1 << (net.g-1))-1)
        require(len(net.gates) <= net.g**2 + net.g + 1)
        print("guard", d, "ANF levels", net.mask, "gates", len(net.gates))


def merged_lift(n, d, rng):
    m = n+3
    net = DenseGuard(m, d)
    b, c, e = n, n+1, n+2
    neg = lambda x: net.xor(x, net.one)
    ids, vals = list(range(n)), list(columns(n))
    for _ in range(6):
        i, j = rng.randrange(len(ids)), rng.randrange(len(ids))
        if rng.randrange(2):
            ids.append(net.mul(ids[i], ids[j]))
            vals.append(vals[i] & vals[j])
        else:
            ids.append(net.xor(ids[i], ids[j]))
            vals.append(vals[i] ^ vals[j])
    two = net.mul(ids[-1], net.mul(c, e))
    singleton = net.mul(e, neg(c))
    for i in range(n+1):
        singleton = net.mul(singleton, neg(i))
    ell = n//2
    inner = net.zero
    for i in range(ell):
        inner = net.xor(inner, net.mul(i, i+ell))
    bent = net.mul(inner, net.mul(neg(c), neg(e)))
    net.finish(net.xor(two, net.xor(bent, singleton)))
    f = net.evaluate({})[0]
    inner_weight = ((1 << ell)-1) * (1 << (n-ell-1))
    w = 2*vals[-1].bit_count()+2*inner_weight+1
    a = (1 << (net.g-1))-1
    require(f.bit_count() == a*w + ((1 << net.g)-a)*(1 << (m-1)))
    for z, v in enumerate(affine_cells(m, net.g, f)):
        if active(d, z):
            require(v.bit_count() == w)
            require(all(j % 2 for j in walsh([(v >> x) & 1 for x in range(1 << m)])))
            require(all(((v >> x) & 1) ==
                        ((x & (x >> ell) & ((1 << ell)-1)).bit_count() % 2)
                        for x in range(1 << (n+1))))
        else:
            require(v == columns(m)[0])
    return net


def slice_tests(net, rng, trials):
    m, g, d = net.m, net.g, net.d
    acceptable = Counter()
    for rep in range(trials):
        fixes = {i: rng.randrange(2) for i in range(len(net.gates)-1) if rng.randrange(17) == 0}
        out, checks = net.evaluate(fixes)
        # Retain random unrestricted combinations and separately target
        # low-degree residuals. The former rarely pass the degree cap.
        if rep % 3 == 0:
            u = out
            for t in checks:
                if rng.randrange(2):
                    u ^= t
        elif rep % 3 == 1:
            u = rng.choice(checks+[out])
        else:
            u = 0
            cap = rng.randrange(1, d+2)
            for t in checks+[out]:
                if degree(m+g, t) <= cap and rng.randrange(2):
                    u ^= t
        cells = affine_cells(m, g, u)
        for z, y in enumerate(cells):
            if z.bit_count() < d:
                require(degree(m, y) <= 1)
        if degree(m+g, u) <= d+1:
            require(all(degree(m, y) <= 1 for y in cells))
        for r in range(d+1):
            v = [1 << i for i in range(m+g)]
            for _ in range(r):
                pivot = v.pop(rng.randrange(len(v)))
                v = [(x ^ pivot) if rng.randrange(2) else x for x in v]
            aff = [rng.randrange(1 << (m+g))]
            for b in v:
                aff += [x ^ b for x in aff]
            restricted = sum(((u >> x) & 1) << j for j, x in enumerate(aff))
            if degree(m+g-r, restricted) > d-r+1:
                continue
            acceptable[r] += 1
            require(v2(len(aff)-2*restricted.bit_count()) >= m-r)
            for z in range(1 << g):
                vector = [0]*(1 << m)
                for x in aff:
                    if x >> m == z:
                        vector[x % (1 << m)] = 1-2*((u >> x) & 1)
                require(sum(a != 0 for a in walsh(vector)) <= 1 << r)
    return acceptable


def error_tests():
    # The best approximation using k Walsh frequencies keeps the k largest
    # Fourier coefficients. Compare the exact integral squared tail.
    checked = 0
    for ell in range(1, 7):
        M = 1 << (2*ell)
        truth = [((x & (x >> ell)).bit_count() % 2) for x in range(M)]
        coeff = walsh(truth)
        require(all(4*x*x == M for x in coeff[1:]) and 4*coeff[0]**2 >= M)
        squares = sorted([x*x for x in coeff], reverse=True)
        tail = sum(squares)
        for k in range(M+1):
            require(4*tail >= M*(M-k))
            if k > 0:
                require(4*tail == M*(M-k))
            if k < M:
                tail -= squares[k]
            checked += 1
    print("squared tail tests", checked)


def main():
    rng = Random(903)
    guard_truth()
    count = Counter()
    for n, d, trials in [(2, 2, 20), (3, 2, 20), (4, 2, 20), (2, 3, 8)]:
        for _ in range(5):
            net = merged_lift(n, d, rng)
            count.update(slice_tests(net, rng, trials))
    print("20 dense count/bent lifts. Accepted affine restrictions", sorted(count.items()))
    require(len(count) == 4)
    error_tests()


if __name__ == "__main__":
    main()
