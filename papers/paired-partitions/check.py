"""Exact checks for the partition family. Only the Python standard library is used."""
from collections import Counter, deque
from itertools import product


def shear(v, i, t):
    z = list(v)
    z[i] = (z[i] + t * z[(i + 1) % 3]) % 5
    return tuple(z)


def transition(v, x):
    return Counter(shear(v, i, c*x) for i in range(3) for c in range(5))


def gap_check():
    # On nonzero triples over the base field, verify the gap with integer pivots.
    V = list(product(range(5), repeat=3))[1:]
    n = len(V)
    rows = {v: transition(v, 1) for v in V}
    assert all(rows[v][w] == rows[w][v] for v in V for w in V)
    # 30n times the matrix (29/30)I + J/n - B. Positive leading minors
    # prove strict positive definiteness by Sylvester's criterion.
    mat = [[29*n*(v == w) + 30 - 2*n*rows[v][w] for w in V] for v in V]
    prev = 1
    for k in range(n):
        pivot = mat[k][k]
        assert pivot > 0
        for i in range(k+1, n):
            for j in range(i, n):
                z = pivot*mat[i][j] - mat[i][k]*mat[k][j]
                val, rem = divmod(z, prev)
                assert not rem
                mat[i][j] = mat[j][i] = val
        prev = pivot
    print("positive leading minors", n, "determinant bits", prev.bit_length())

    # Recover the comparison operator directly from intersecting fibres.
    cross = 0
    for a, b in product(range(5), repeat=2):
        co = {v: Counter() for v in V}
        for v, i, c in product(V, range(3), range(5)):
            co[shear(v, i, c*a)][shear(v, i, c*b)] += 1
        for v in V:
            assert co[v] == transition(v, b-a)
            cross += 1
    print("cross-incidence rows", cross)


def heisenberg():
    # Independent of the value of the extension parameter. Coordinates
    # record coefficients of x, x and x^2, respectively.
    abc = list(product(range(5), repeat=3))
    xyx = Counter(((a+c) % 5, b, (b*c) % 5) for a, b, c in abc)
    xyz = Counter(abc)
    pure = Counter((a, 0, 0) for a, b in product(range(5), repeat=2))
    xz = Counter((a, 0, c) for a, c in product(range(5), repeat=2))
    assert xyx + xz == xyz + pure
    print("XYX identity", sum(xyx.values()), "products")

class Field:
    """Coordinates modulo a monic polynomial, with replacement for its top power."""

    def __init__(self, rel):
        self.rel = rel
        self.m = len(rel)
        self.V = list(product(range(5), repeat=self.m))
        self.zero = self.V[0]
        self.one = (1,) + self.zero[1:]
        for x in self.V[1:]:
            assert self.power(x, len(self.V)-1) == self.one

    def add(self, x, y):
        return tuple((a+b) % 5 for a, b in zip(x, y))

    def mul(self, x, y):
        z = [0] * (2*self.m-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[i+j] += a*b
        for i in range(self.m-2, -1, -1):
            for j, c in enumerate(self.rel):
                z[i+j] += c*z[i+self.m]
        return tuple(a % 5 for a in z[:self.m])

    def power(self, x, n):
        r = self.one
        while n:
            if n % 2:
                r = self.mul(r, x)
            n //= 2
            x = self.mul(x, x)
        return r

    def degree(self, x):
        y = x
        for i in range(1, self.m+1):
            y = self.power(y, 5)
            if y == x:
                return i
        raise ValueError

    def orbit(self, x):
        seed = (self.one, self.zero, self.zero)
        todo = deque([seed])
        found = {seed}
        table = {(a, b): self.add(a, self.mul(b, x)) for a, b in product(self.V, repeat=2)}
        while todo:
            v = todo.popleft()
            for i in range(3):
                w = list(v)
                w[i] = table[v[i], v[(i+1) % 3]]
                u = tuple(w)
                if u not in found:
                    todo.append(u)
                    found.add(u)
        return len(found)


def extensions():
    K = Field((4, 4, 0))  # t^3 + t + 1
    tags = [a for a in K.V if not a[0]]
    tests = 0
    for a, b in product(tags, repeat=2):
        if a != b:
            x = K.add(a, tuple(-c for c in b))
            assert K.degree(K.power(x, 3)) == 3
            tests += 1
    print("cubic extension tags", len(tags), "distinct pairs", tests)
    L = Field((2, 0))  # t^2 - 2
    bad = [(a, L.orbit(a)) for a in L.V if L.degree(a) == 2
           and L.degree(L.power(a, 3)) == 1]
    assert len(bad) == 8 and all(t == 124 for _, t in bad)
    good = next(a for a in L.V if L.degree(L.power(a, 3)) == 2)
    assert L.orbit(good) == 25**3 - 1
    print("quadratic counterexamples", len(bad), "first", bad[0], "good orbit", 25**3-1)



def components():
    # For one template, independently count separated pairs and verify
    # positivity of the cut on a spread of deterministic small and large sets.
    V = list(product(range(5), repeat=3))[1:]
    S = list(product(range(3), range(5), V))
    groups = []
    for j in range(2):
        buckets = {v: [] for v in V}
        for k, (i, c, v) in enumerate(S):
            buckets[shear(v, i, c*j)].append(k)
        assert all(len(B) == 15 for B in buckets.values())
        groups.extend(buckets.values())
    from random import Random
    rng = Random(912)
    for t in range(1, 101):
        n = len(S)*t//200
        U = set(rng.sample(range(len(S)), n)) if t % 2 else set(range(n))
        inside = [sum(k in U for k in B) for B in groups]
        boundary = sum(z*(15-z) for z in inside)
        assert boundary*4 >= len(U) and sum(inside) == 2*len(U)
        loads = [rng.randrange(4) if k in U else 0 for k in range(len(S))]
        diff = layers = 0
        for B in groups:
            vals = [loads[k] for k in B]
            diff += sum(abs(a-b) for j, a in enumerate(vals) for b in vals[:j])
            for level in range(1, 4):
                m = sum(z >= level for z in vals)
                layers += m*(15-m)
        assert diff == layers and 4*diff >= sum(loads)
    print("cut and coarea cases", 100)


def binary_code():
    # F_8 defined by y^3+y+1. Check all tags of bit length four.
    def mul(a, b):
        z = 0
        for _ in range(3):
            z ^= (a if b & 1 else 0)
            b >>= 1
            a = (a << 1) ^ (11 if a & 4 else 0)
        return z

    def word(k):
        out = []
        for x in range(8):
            v = 0
            for a in range(3, -1, -1):
                v = mul(x, v) ^ ((k >> a) & 1)
            out.extend((v & i).bit_count() % 2 for i in range(8))
        return out

    W = [word(k) for k in range(16)]
    ds = [sum(x != y for x, y in zip(a, b)) for i, a in enumerate(W) for b in W[:i]]
    assert len(ds) == 120 and min(ds) >= 16
    print("tag pairs", len(ds), "minimum binary distance", min(ds), "of", len(W[0]))


if __name__ == "__main__":
    gap_check()
    heisenberg()
    extensions()
    components()
    binary_code()
