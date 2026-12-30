"""Verify cuts, regrouping, affine slices, and a count-preserving guarded DAG.

Each bit position is an assignment in little-endian order. Payload bits are
low, guards high. Primary inputs are never cut. Internal wires can be cut,
in which case their recomputed values remain available for checking.
"""
from collections import Counter
from functools import cache
from itertools import product
from random import Random

from check import require, v2


@cache
def columns(n):
    return [sum(1 << x for x in range(1 << n) if x & (1 << j)) for j in range(n)]


@cache
def degree(n, table):
    for i, mask in enumerate(columns(n)):
        table ^= (table << (1 << i)) & mask
    return max([0]+[k.bit_count() for k in range(1 << n) if (table >> k) & 1])


def walsh(values):
    a = list(values)
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2*step):
            for j in range(i, i+step):
                x, y = a[j], a[j+step]
                a[j], a[j+step] = x+y, x-y
        step *= 2
    return a


def affine_cells(m, g, table):
    width = 1 << m
    mask = (1 << width)-1
    return [(table >> (z*width)) & mask for z in range(1 << g)]


class Guarded:
    def __init__(self, m, g):
        self.m, self.g = m, g
        self.n = m+g
        self.one = self.n
        self.gates = []
        self.ones = (1 << (1 << self.n))-1

    def raw(self, op, u, v):
        self.gates.append((op, u, v))
        return self.n+len(self.gates)

    def xor(self, u, v):
        return self.raw("+", u, v)

    def guard(self, u):
        for i in range(self.m, self.n):
            u = self.raw("*", u, i)
        return u

    def mul(self, u, v):
        return self.raw("*", self.guard(u), v)

    def finish(self, u):
        # Off the active slice return the first input. In particular both
        # the total number of ones and the number of zeros are large.
        return self.xor(0, self.guard(self.xor(0, u)))

    def evaluate(self, fixes):
        w = columns(self.n)+[self.ones]
        checks = []
        for i, (op, u, v) in enumerate(self.gates):
            bit = (w[u] & w[v]) if op == "*" else (w[u] ^ w[v])
            if i in fixes:
                checks.append(bit ^ (self.ones if fixes[i] else 0))
                bit = self.ones if fixes[i] else 0
            w.append(bit)
        return w[-1], checks


def repeated_product(m, g):
    circuit = Guarded(m, g)
    acc = 0
    for i in range(1, m):
        acc = circuit.mul(acc, i)
    circuit.finish(acc)
    return circuit


def all_grids(m, g):
    net = repeated_product(m, g)
    n, N = m+g, 1 << (m+g)
    total = net.evaluate({})[0]
    act = affine_cells(m, g, total)[-1]
    require(act.bit_count() == 1)
    available = len(net.gates)-1
    counts = Counter()
    smallest = 1 << 100
    chosen = 0
    for mask in range(1 << available):
        wires = [i for i in range(available) if mask >> i & 1]
        k = len(wires)
        num = Counter()
        legal = True
        for choices in product(range(2), repeat=k):
            chosen += 1
            out, checks = net.evaluate(dict(zip(wires, choices)))
            eqs = checks+[out ^ net.ones]
            for u in eqs:
                cells = affine_cells(m, g, u)
                require(all(degree(m, t) <= 1 for t in cells[:-1]))
                if degree(n, u) > g+1:
                    legal = False
                else:
                    require(degree(m, cells[-1]) <= 1)
            if legal:
                terms = [0]
                for u in eqs:
                    terms += [a ^ u for a in terms]
                for a in terms:
                    # Combine identical phases and cancel opposite phases.
                    if a & 1:
                        num[net.ones ^ a] -= 1
                    else:
                        num[a] += 1
        if not legal:
            continue
        terms = {key: count for key, count in num.items() if count}
        require(k+1 >= m and len(terms) >= 1 << m)
        require(all(v2(N-2*t.bit_count()) >= m for t in terms))
        require(sum(mult*(N-2*t.bit_count()) for t, mult in terms.items())
                == total.bit_count() << (k+1))
        for x in range(N):
            v = sum(c*(1-2*((t >> x) & 1)) for t, c in terms.items())
            require(v == (((total >> x) & 1) << (k+1)))
        smallest = min(smallest, len(terms))
        counts[k] += 1
    require(chosen == 3**available and counts)
    print("m,g", m, g, "all cut/guess pairs", chosen, "legal cuts by size",
          dict(sorted(counts.items())), "min grouped", smallest)


def coset(n, r, rng):
    # Start with the entire cube. Restrict r independent linear combinations,
    # ensuring one active assignment remains.
    origin = ((1 << n)-1) ^ rng.randrange(16)
    basis = [1 << i for i in range(n)]
    for _ in range(r):
        v = basis.pop(rng.randrange(len(basis)))
        for i in range(len(basis)):
            if rng.randrange(2):
                basis[i] ^= v
    points = [origin]
    for b in basis:
        points += [v ^ b for v in points]
    return points


def slices(rng):
    m, g = 4, 3
    net = repeated_product(m, g)
    active = (1 << net.n) - (1 << m)
    for r in range(4):
        hit, peak = 0, 0
        for _ in range(800):
            fixes = {i: rng.randrange(2) for i in range(len(net.gates)-1) if rng.randrange(3) == 0}
            out, checks = net.evaluate(fixes)
            u = out
            for t in checks:
                if rng.randrange(2):
                    u ^= t
            points = coset(net.n, r, rng)
            restricted = sum(((u >> x) & 1) << i for i, x in enumerate(points))
            if degree(net.n-r, restricted) > g-r+1:
                continue
            hit += 1
            vector = [0]*(1 << m)
            for x in points:
                if x >= active:
                    vector[x-active] = 1-2*((u >> x) & 1)
            support = sum(v != 0 for v in walsh(vector))
            require(0 < support <= 1 << r)
            require(v2(len(points)-2*restricted.bit_count()) >= m-r)
            peak = max(peak, support)
        require(hit > 0)
        print("codim", r, "usable restrictions", hit, "max active support", peak)


def count_lift(rng):
    tested = 0
    for n, g in product(range(1, 5), range(1, 4)):
        for _ in range(40):
            M = n+3
            b, c, d = n, n+1, n+2
            net = Guarded(M, g)
            ids, vals = list(range(n)), list(columns(n))
            for _ in range(8):
                i, j = rng.randrange(len(ids)), rng.randrange(len(ids))
                if rng.randrange(2):
                    ids.append(net.mul(ids[i], ids[j]))
                    vals.append(vals[i] & vals[j])
                else:
                    ids.append(net.xor(ids[i], ids[j]))
                    vals.append(vals[i] ^ vals[j])
            # On the active slice admit two copies (free b, c=d=1) of f, or
            # exactly one all-zero assignment.
            two = net.mul(ids[-1], net.mul(c, d))
            zero = net.one
            for i in range(M):
                zero = net.mul(zero, net.xor(net.one, i))
            net.finish(net.xor(two, zero))
            f = net.evaluate({})[0]
            target = 2*vals[-1].bit_count()+1
            require(f.bit_count() == ((1 << g)-1)*(1 << (M-1))+target)
            act = affine_cells(M, g, f)[-1]
            require(act.bit_count() == target)
            require(all(v % 2 for v in walsh([(act >> x) & 1 for x in range(1 << M)])))
            for _ in range(8):
                cuts = {j: rng.randrange(2) for j in range(len(net.gates)-1) if rng.randrange(7) == 0}
                out, checks = net.evaluate(cuts)
                for t in [out]+checks:
                    cells = affine_cells(M, g, t)
                    require(all(degree(M, z) <= 1 for z in cells[:-1]))
                    if degree(M+g, t) <= g+1:
                        require(degree(M, cells[-1]) <= 1)
            tested += 1
    print("count lifts", tested, "random cuts", 8*tested)


def main():
    rng = Random(9091)
    for m, g in [(2, 1), (3, 1), (3, 2)]:
        all_grids(m, g)
    slices(rng)
    count_lift(rng)
    for g in range(8):
        # The phase of x_1 x_2 z_1 ... z_g defeats the next degree cap.
        h = 1 << ((1 << (g+2))-1)
        require(degree(g+2, h) == g+2 and degree(2, affine_cells(2, g, h)[-1]) == 2)
    print("next-degree counterexamples", 8)


if __name__ == "__main__":
    main()
