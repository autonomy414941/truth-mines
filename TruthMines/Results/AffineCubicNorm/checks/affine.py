"""Cubic affine counterexamples, using integer arithmetic and subset determinants.

The dyadic computation constructs all entries of the two by two group-ring
matrix and computes its 14 by 14 deleted-permutation determinant separately.
"""

from itertools import product


class Cubic:
    """Unramified ring mod p^6 with basis 1, x, x^2 and x^3 = A*x+B."""

    zero = (0, 0, 0)
    one = (1, 0, 0)
    x = (0, 1, 0)

    def __init__(self, p):
        self.p, self.mod, self.d = p, p**6, p**3-1
        self.A, self.B = next((a, b) for a, b in product(range(1, p), repeat=2)
                              if all((x**3-a*x-b) % p for x in range(p)))
        y = self.power(self.x, p)
        for _ in range(3):
            error = self.add(self.power(y, 3), self.scale(-self.A, y), self.num(-self.B))
            deriv = self.add(self.scale(3, self.mul(y, y)), self.num(-self.A))
            y = self.add(y, self.scale(-1, self.mul(error, self.inv(deriv))))
        self.phi = y
        self.phi2 = self.mul(y, y)
        assert self.power(y, 3) == self.add(self.scale(self.A, y), self.num(self.B))
        assert self.frob(self.frob(y)) == self.x
        self.eta = next(self.power(z, p**6) for z in product(range(p), repeat=3)
                        if z != self.zero and all(
                            self.red(self.power(z, i)) != self.one
                            for i in range(1, self.d) if not self.d % i))
        self.roots = [self.power(self.eta, i) for i in range(self.d)]
        self.logs = {self.red(z): i for i, z in enumerate(self.roots)}
        assert len(self.logs) == self.d and self.power(self.eta, self.d) == self.one
        assert self.frob(self.eta) == self.power(self.eta, p)

    def num(self, n):
        return (n % self.mod, 0, 0)

    def red(self, u):
        return tuple(c % self.p for c in u)

    def scalar(self, u):
        assert u[1:] == (0, 0)
        return u[0]

    def add(self, *args):
        return tuple(sum(x) % self.mod for x in zip(*args)) if args else self.zero

    def scale(self, n, u):
        return tuple(n*c % self.mod for c in u)

    def mul(self, u, v):
        a, b, c = u
        x, y, z = v
        h, k = b*z + c*y, c*z
        return ((a*x+self.B*h) % self.mod,
                (a*y+b*x+self.A*h+self.B*k) % self.mod,
                (a*z+b*y+c*x+self.A*k) % self.mod)

    def power(self, x, n):
        out = self.one
        while n:
            if n % 2:
                out = self.mul(out, x)
            x = self.mul(x, x)
            n //= 2
        return out

    def inv(self, x):
        y = self.power(x, self.d*self.p**5-1)
        assert self.mul(y, x) == self.one
        return y

    def frob(self, x):
        return self.add(self.num(x[0]), self.scale(x[1], self.phi), self.scale(x[2], self.phi2))

    def trace(self, x):
        y = self.frob(x)
        return self.scalar(self.add(x, y, self.frob(y)))

    def entry(self, i, j):
        # Translation by 1 in the complement eigenbasis.
        result = self.zero
        for k, t in enumerate(self.roots):
            v = self.red(self.add(t, self.one))
            if v != self.zero:
                result = self.add(result, self.roots[(k*j-self.logs[v]*i) % self.d])
        return self.add(self.scale(pow(self.d, -1, self.mod), result), self.num(-(j == 0)))

    def weights(self):
        p, d = self.p, self.d
        weights = []
        for i in range(d):
            row = []
            for j in range(d):
                c = self.entry(i, j)
                if i == j:
                    assert c == self.num(-pow(d, -1, self.mod))
                row.append(next(a for a in range(6) if any(x % (p**(a+1)) for x in c)))
            weights.append(row)
        for i, j in product(range(d), repeat=2):
            if i != j:
                assert weights[i][j]+weights[j][i] == 3
                assert all(weights[i][k]+weights[k][j] >= weights[i][j] for k in range(d))
        assert weights[1][p] == 1 and weights[p][1] == 2
        return weights


class Polys:
    """Sparse truncated polynomials with unramified coefficients."""

    def __init__(self, ring, length):
        self.R, self.length = ring, length

    def term(self, n=0, value=None):
        if value is None:
            value = self.R.one
        return {n: value} if n < self.length and value != self.R.zero else {}

    def add(self, *ys):
        v = {}
        for y in ys:
            for i, c in y.items():
                v[i] = self.R.add(v.get(i, self.R.zero), c)
        return {i: c for i, c in v.items() if c != self.R.zero}

    def scale(self, a, y):
        if isinstance(a, int):
            a = self.R.num(a)
        return self.add({i: self.R.mul(a, c) for i, c in y.items()})

    def mul(self, y, z):
        return self.add(*(self.term(i+j, self.R.mul(c, d))
                          for i, c in y.items() for j, d in z.items() if i+j < self.length))

    def frob(self, y):
        return {i: self.R.frob(c) for i, c in y.items()}

    def determinant(self, matrix):
        return subset_det(matrix, self.term(), self.add, self.mul, lambda x: self.scale(-1, x))


def subset_det(matrix, one, add, mul, neg):
    """Leibniz expansion sharing all prefixes with a given set of columns."""
    dp = {0: one}
    for row in matrix:
        nxt = {}
        for mask, val in dp.items():
            for j, x in enumerate(row):
                if x and not mask & (1 << j):
                    z = mul(val, x)
                    if (mask >> (j+1)).bit_count() % 2:
                        z = neg(z)
                    key = mask | (1 << j)
                    nxt[key] = add(nxt[key], z) if key in nxt else z
        dp = nxt
    return dp[(1 << len(matrix))-1]


def scalar_exclusion(R, b):
    # Below degree 3b, the first p-digit forces b trace-zero coefficients.
    # Compute every resulting vector of e_2 coefficients through degree b-1.
    p = R.p
    tr0 = [z for z in product(range(p), repeat=3) if R.trace(z) % p == 0]
    assert len(tr0) == p**2
    pair = {(x, y): R.trace(R.mul(x, R.frob(y))) % p for x, y in product(tr0, repeat=2)}
    vectors = {tuple(sum(pair[v[i], v[h-i]] for i in range(h+1)) % p for h in range(b))
               for v in product(tr0, repeat=b)}
    assert (0,)*(b-1)+(1,) not in vectors
    print(f"p={p}, trace-zero vectors checked={len(tr0)**b}, e2 images={len(vectors)}")


def witness(R, length):
    p = R.p
    a = 2 if p == 3 else 3
    b = a+1
    assert length >= 3*b+1
    P = Polys(R, length)
    plus, mul, scale, T = P.add, P.mul, P.scale, P.term
    theta = R.eta
    change = R.add(R.frob(theta), R.scale(-1, theta))
    gamma = next(x for x in R.roots if R.trace(R.mul(change, x)) % p == 1)
    if p == 2:
        assert R.red(R.power(theta, 3)) == R.red(R.add(theta, R.one))
        gamma = theta
        assert R.trace(R.mul(change, gamma)) % p == 1
    h = plus(T(a), scale(p, T(0, theta)))
    r = T(a-1, gamma)
    s = scale(-1, plus(T(1, theta), P.frob(P.frob(r))))
    rs = mul(r, s)
    assert all(i >= a for i in rs)
    k = plus(scale(p*p, {i-a: c for i, c in rs.items()}),
             scale(-1, T(length-a)), scale(p, T(length-2*a, theta)),
             scale(-p*p, T(length-3*a, R.mul(theta, theta))))
    # The adjugate of W.
    D = [[scale(p, s), scale(-1, h)],
         [scale(-1, plus(mul(scale(p, s), T(1)), k)), plus(mul(h, T(1)), scale(p, r))]]
    z = P.determinant(D)
    assert all(all(c % (p**3) == 0 for c in x) for x in z.values())
    blocks = [D]
    for _ in range(2):
        blocks.append([[P.frob(x) for x in row] for row in blocks[-1]])
    matrix = [[{} for _ in range(6)] for _ in range(6)]
    for i, block in enumerate(blocks):
        for u in range(2):
            for v in range(2):
                matrix[2*i+u][2*i+v] = block[u][v]
            matrix[2*i+u][(2*i+2+u) % 6] = T(0, R.num(p))
    result = {i: R.scalar(x) for i, x in P.determinant(matrix).items()}
    assert all(k % p**3 == 0 for k in result.values())
    for i in range(length):
        predicted = p**5*(i == 2*b-1) + p**3*(i == 3*b)
        assert (result.get(i, 0)-predicted) % p**(6 if i < length-a else 5) == 0
    if (p, length) == (2, 13):
        assert result == {7: 32, 11: 32, 12: 40}
        full_dyadic_check(P, blocks, result)
    print(f"p={p}, lambda={length}, det={dict(sorted(result.items()))}")
    return result


def full_dyadic_check(P, blocks, expected):
    """Descend the complement idempotents and check all 56 group coefficients."""
    R = P.R
    d, mod, length = R.d, R.mod, P.length
    assert (d, mod, length) == (7, 64, 13)
    dn = pow(d, -1, mod)
    idx = (1, 2, 4)
    identity = [[P.term(), {}], [{}, P.term()]]
    chart = {i: blocks[idx.index(i)] if i in idx else identity for i in range(d)}
    elements = [(a, l) for a in [R.zero, *R.logs] for l in range(d)]
    coeff = {g: [[{}, {}], [{}, {}]] for g in elements}
    C = R.entry(1, 2)
    factor = R.inv(tuple(x // 2 for x in C))
    assert R.mul(C, factor) == R.num(2)
    for i in range(d):
        for l in range(d):
            # Complement idempotent e(i).
            c = R.scale(dn, R.roots[(i*l) % d])
            M = coeff[R.zero, l]
            for u, v in product(range(2), repeat=2):
                M[u][v] = P.add(M[u][v], P.scale(c, chart[i][u][v]))
    for i in idx:
        j = 2*i % d
        assert R.mul(R.entry(i, j), factor) == R.num(2)
        for l, h in product(range(d), repeat=2):
            # The product of complement power l, translation by 1, power h.
            M = coeff[R.red(R.roots[l]), (l+h) % d]
            c = R.scale(dn*dn, R.mul(factor, R.roots[(i*l+j*h) % d]))
            for u in range(2):
                M[u][u] = P.add(M[u][u], P.term(0, c))
        factor = R.frob(factor)
    for i, u, v in product(range(d), range(2), range(2)):
        ev = P.add(*(P.scale(R.roots[-i*l % d], coeff[a, l][u][v]) for a, l in elements))
        assert ev == chart[i][u][v]

    # Switch to rational coefficients and the basis [x]-[0], x != 0.
    def add(x, y):
        z = dict(x)
        for i, c in y.items():
            z[i] = (z.get(i, 0)+c) % mod
            if z[i] == 0:
                del z[i]
        return z

    def neg(x):
        return {i: (-c) % mod for i, c in x.items()}

    def mul(x, y):
        z = {}
        for i, c in x.items():
            for j, e in y.items():
                if i+j < length:
                    z[i+j] = (z.get(i+j, 0) + c*e) % mod
        return {i: c for i, c in z.items() if c}

    H = [[{} for _ in range(2*d)] for _ in range(2*d)]
    for a, l in elements:
        for u, v in product(range(2), repeat=2):
            # This asserts that the coefficients descend to Z/64.
            c = {i: R.scalar(z) for i, z in coeff[a, l][u][v].items()}
            for j in range(d):
                y = R.red(R.add(a, R.roots[(l+j) % d]))
                if y != R.zero:
                    i = d*u+R.logs[y]
                    H[i][d*v+j] = add(H[i][d*v+j], c)
                if a != R.zero:
                    i = d*u+R.logs[a]
                    H[i][d*v+j] = add(H[i][d*v+j], neg(c))
    direct = subset_det(H, {0: 1}, add, mul, neg)
    assert direct == expected
    print("All 56 group coefficients descend, all 7 linear blocks agree, "
          "direct 14x14 determinant agrees")


if __name__ == "__main__":
    for prime in (2, 3, 5):
        ring = Cubic(prime)
        if prime <= 3:
            ring.weights()
        degree = 3 if prime == 3 else 4
        scalar_exclusion(ring, degree)
        for n in (3*degree+1, 3*degree+2, 3*degree+6):
            witness(ring, n)
