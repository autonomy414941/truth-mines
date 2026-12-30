"""Adaptive spanning-tree deletion, geometry and finite-action diagnostics.
Standard Python only. Explicit checks run under -O.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def need(ok):
    if not ok:
        raise ArithmeticError("adaptive deletion check failed")


def add(x, i, step=1):
    return tuple((v + step * (a == i)) % 7 for a, v in enumerate(x))


def cube(x, axes):
    return frozenset((y, *sorted(set(axes)-{i}))
                     for i in axes for y in (x, add(x, i)))


def edges(f):
    x, i, j = f
    return frozenset(((x, i), (x, j), (add(x, j), i), (add(x, i), j)))


def submasks(m):
    b = m
    while True:
        yield b
        if not b:
            return
        b = (b-1) & m


def bits(m):
    while m:
        t = m & -m
        m -= t
        yield t


class Config:
    def __init__(self, faces):
        self.faces = sorted(faces)
        self.n = len(faces)
        self.universe = (1 << self.n) - 1
        self.E = sorted(set().union(*(edges(f) for f in faces)))
        self.ends = [(x, add(x, i)) for x, i in self.E]
        self.stars = defaultdict(int)
        self.inc = {}
        for i, f in enumerate(self.faces):
            self.inc[1 << i] = sum(1 << self.E.index(e) for e in edges(f))
            for t in bits(self.inc[1 << i]):
                self.stars[t] |= 1 << i

    def explore(self, active, root, high=False):
        # The instruction stream never consults 'active' off the queried star.
        parent = {}

        def find(x):
            while parent.setdefault(x, x) != x:
                x = parent[x]
            return x

        b, todo = root, self.inc[root]
        done = chord = hood = 0
        while todo:
            t = (1 << (todo.bit_length()-1)) if high else (todo & -todo)
            todo -= t
            done |= t
            x, y = self.ends[t.bit_length()-1]
            x, y = find(x), find(y)
            if x != y:
                parent[y] = x
                continue
            chord |= t
            hood |= self.stars[t]
            new = (active & self.stars[t]) & ~b
            b |= new
            for f in bits(new):
                todo |= self.inc[f] & ~done
        need(not (b & ~hood))
        need(b == (active & hood))
        need(chord.bit_count() == done.bit_count() - len(parent) + 1)
        return b, chord, hood

    def parity(self):
        # Z2 Haar moment, unweighted.
        a = [0] * (1 << self.n)
        for i in range(1, 1 << self.n):
            t = i & -i
            a[i] = a[i-t] ^ self.inc[t]
        return [v == 0 for v in a]

    def exhaustive(self, root, high):
        m = self.parity()
        parts = set()
        hist = Counter()
        for rest in submasks(self.universe ^ root):
            a = rest | root
            b, k, hood = self.explore(a, root, high)
            need(m[a] == (m[b] and m[a ^ b]))
            parts.add((b, k, hood))
            hist[(b, hood)] += 1
        # Check reconstruction of every cylinder. A second run at the base
        # support must reproduce the chord set and its whole neighborhood.
        for b, k, hood in parts:
            need(self.explore(b, root, high) == (b, k, hood))
            need(hist[(b, hood)] == 1 << (self.n-hood.bit_count()))
        need(len({b for b, _, _ in parts}) == len(parts))
        return (len(parts), sum(m[b] for b, k, h in parts), sum(m))

    def complex_checks(self, rng):
        # Independent direct partition vs recursion at Gaussian integer weights.
        # Every exponent and final integer stays inside exact integer range
        # of both components of this Python complex calculation.
        mom = self.parity()
        for trial in range(12):
            weights = {t: complex(rng.choice((-1, 1)), rng.choice((-1, 1)))
                       for t in self.inc}
            values = [1+0j] * (1 << self.n)
            for a in range(1, 1 << self.n):
                values[a] = weights[a & -a] * values[a - (a & -a)]

            def z(s):
                return sum(values[a] for a in submasks(s) if mom[a])

            s = self.universe if trial < self.n//2 else rng.randint(1, self.universe)
            root = rng.choice(list(bits(s)))
            cand = z(s ^ root)
            for a in submasks(s ^ root):
                b = a | root
                if not mom[b]:
                    continue
                block, k, hood = self.explore(b, root, trial % 2)
                if block == b:
                    cand += values[b] * z(s & ~hood)
            need(cand == z(s))


def psi(k):
    return (0, 2, 1)[min(k, 2)]  # 4 times the price


def corner_checks():
    # 8 directed links at one site, with opposite labels paired.
    # At degree 3 all possible nontrivial masks are triangles on three axes.
    triangles = [sum(1 << (2*i+b) for i, b in zip(axes, signs))
                 for axes in combinations(range(4), 3)
                 for signs in product((0, 1), repeat=3)]
    need(len(set(triangles)) == 32)
    maxima = Counter()
    for k in range(256):
        f = sum(psi((k & t).bit_count()) for t in triangles)
        need(f <= 48)
        d = k.bit_count()
        maxima[d] = max(maxima[d], f)
    need(list(maxima[i] for i in range(9)) == [0, 24, 48, 48, 48, 40, 36, 32, 32])
    # A missing orientation average is false. With one specified edge of a
    # specified triangle touched, the endpoint price is 1/2 > 3/8.
    need(psi(1)*2 > 3)
    # Two-use test at the six incident faces. The two excluded directions
    # can be opposite or adjacent. Count actual elementary cube boundaries.
    o = (0,)*4
    e = (o, 0)
    cubes = [cube(add(add(o, i, -r), j, -s), (0, i, j))
             for i, j in combinations(range(1, 4), 2)
             for r, s in product(range(2), repeat=2)]
    need(len(set(cubes)) == 12)
    incident = {p for b in cubes for p in b if e in edges(p)}
    need(len(incident) == 6)
    h = Counter(sum(not bool(set(b) & set(pair)) for b in cubes)
                for pair in combinations(incident, 2))
    need(h == {4: 3, 5: 12})
    need(all(sum(f in b for b in cubes) == 4 for f in incident))
    print("triangle maxima /128", [maxima[i] for i in range(9)],
          "admissible elementary cubes", sorted(h.items()))


def graph_checks():
    # Check every edge subset of a 3-cube. A four-cycle forces the 1/4
    # price if isolated edges cost exactly one. An isolated edge forces 1/2.
    a = cube((0,)*4, (0, 1, 2))
    g = Config(a)
    hist = Counter()
    for k in range(1, 1 << len(g.E)):
        deg = Counter(v for t in bits(k) for v in g.ends[t.bit_length()-1])
        price = sum(psi(r) for r in deg.values())
        need(price >= 4)
        if price == 4:
            hist[k.bit_count()] += 1
    need(hist == {1: 12, 4: 6})
    # Foil for retaining a cycle: the 4 shared links of one face of the
    # closed cube. Each piece is open and its individual moment vanishes.
    m = g.parity()
    need(m[g.universe] and not m[1] and not m[g.universe ^ 1])
    # Fundamental Haar contraction. A coherently oriented edge identifies
    # strand indices of the two incident faces at the same endpoint.
    strands = {(f, x): {(f, x)} for f in a for x in set().union(
        *((v, add(v, i)) for v, i in edges(f)))}
    for edge, tips in zip(g.E, g.ends):
        p, q = [f for f in a if edge in edges(f)]
        for x in tips:
            u = strands[p, x] | strands[q, x]
            for v in u:
                strands[v] = u
    loops = len({frozenset(x) for x in strands.values()})
    need(loops == 8 and Q(2**(loops+g.n), 2**len(g.E)) == 4)
    print("saturating nonempty cube subgraphs", sorted(hist.items()))


def main():
    corner_checks()
    graph_checks()
    o = (0,)*4
    a = cube(o, (0, 1, 2))
    b = cube(add(o, 0), (0, 1, 2))
    c = cube(add(o, 2, -1), (0, 2, 3))
    d = cube(add(add(o, 0, -1), 1, -1), (0, 1, 3))
    rng = Random(800440)
    total = 0
    for faces in (a, a | b, a | c, (a ^ b) | d, (a | c) ^ d):
        g = Config(faces)
        pairs = []
        for high in (False, True):
            root = 1 << (g.n - 1) if high else 1
            pairs.append(g.exhaustive(root, high))
            total += 1 << (g.n-1)
        g.complex_checks(rng)
        print("faces", g.n, "cylinders, live bases, closed subsets", pairs)
    print("support classifications", total, "complex identities", 60)
    need(total >= 150000)


if __name__ == "__main__":
    main()
