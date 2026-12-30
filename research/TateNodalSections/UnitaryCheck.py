"""Exact stress tests for prime cyclic covers. No research data are inputs.

The character calculation at the Fermat point uses raw counts in two
cyclic groups, then Teichmueller evaluation at the residue prime.
An independent point count uses only convolution in the additive field.
"""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import factorial, gcd, prod


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def order_orbits(k, u, paired=True):
    group = {1}
    v = u % k
    while v != 1:
        check(v != 0 and v not in group, (k, u))
        group.add(v)
        v = u*v % k
    if paired:
        group |= {k-x for x in group}
    reps, left = [], set(range(1, k))
    while left:
        x = min(left)
        reps.append(x)
        left -= {x*y % k for y in group}
    return sorted(group), reps


def rank(rows):
    m = [r.copy() for r in rows]
    i = 0
    for j in range(len(m[0])):
        u = next((a for a in range(i, len(m)) if m[a][j]), None)
        if u is None:
            continue
        m[u], m[i] = m[i], m[u]
        for a in range(i+1, len(m)):
            if m[a][j]:
                m[a] = [m[i][j]*x-m[a][j]*y for x, y in zip(m[a], m[i])]
                v = gcd(*m[a])
                if v:
                    m[a] = [x//v for x in m[a]]
        i += 1
    return i


def hodge(n, k, b):
    s, d = n+1, k*b
    D = ((d-1)**s - (-1)**s)//d
    c, rem = divmod(D-s*(-1)**(s-1), k)
    check(c > 0 and not rem, (n, d, c))
    counts = [1]
    for _ in range(s):
        new = [0]*(len(counts)+d-1)
        for j, v in enumerate(counts):
            for t in range(1, d):
                new[t+j] += v
        counts = new
    weights = [0]
    for j in range(1, k):
        h = [counts[a] if a < len(counts) else 0
             for a in (d*(r+1)-b*j for r in range(n+1))]
        w2 = sum(t*(2*r-n) for r, t in enumerate(h))
        check(sum(h) == D and w2 == c*(2*j-k), (n, k, b, j, h, D, w2))
        check(any(x*y for x, y in zip(h, h[1:])), (n, k, b, j, h))
        weights.append(w2)
    if n % 2:
        check(D % 2 == d % 2, (n, k, b, D))
    return D, c, weights


def hodge_tests():
    a, sets, controls = 0, 0, 0
    for k in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        for n in range(2, 11):
            for b in (1, 2, 3):
                if n == 2 and k*b < 5:
                    continue
                D, c, w = hodge(n, k, b)
                a += 1
                if (n, k, b) in [(3, 3, 1), (4, 5, 1), (4, 5, 2), (4, 13, 1)]:
                    print("Hodge n,k,b", n, k, b, "D", D, "width bound", c)
        seen = set()
        for u in range(1, k):
            H, _ = order_orbits(k, u, False)
            if tuple(H) in seen:
                continue
            seen.add(tuple(H))
            _, J = order_orbits(k, u)
            M = [[sum(w[i*j*v % k] for v in H) for j in J] for i in J]
            if len(H) % 2:
                check(rank(M) == len(J), (k, H, J, M))
                if len(H) > 1:
                    check(all((v+c*k*len(H)) % (2*c*k) == 0
                              for row in M for v in row), ("width", k, H, M))
                sets += 1
            else:
                check(rank(M) == 0, ("even control", k, H))
                controls += 1
    # Repeated prime, varying branch degree. The two centered lists
    # give proportional columns even if all embeddings are used.
    rows = []
    w1, w2 = hodge(4, 5, 1)[2], hodge(4, 5, 2)[2]
    for i in range(1, 5):
        rows.append([w[i*j % 5] for w in (w1, w2) for j in [1, 2]])
    check(rank(rows) == 2, rows)
    print("Hodge grids", a, "odd quotient ranks", sets,
          "vanishing even averages", controls, "repeated k=5 rank 2/4")


def straightening(c, D):
    # A unitriangular minor proved directly by checking every entry.
    # Also check each eliminated permutation by expanding the alternating
    # identity on every basis word on D letters for the small cases.
    cols, elim = [], []
    for pi in permutations(range(c)):
        colors, paths = [], []
        for i, v in enumerate(pi):
            path = max((paths[j] for j in range(i) if pi[j] > v),
                       key=len, default=())+(i,)
            paths.append(path)
            colors.append(len(path)-1)
        if max(colors) < D:
            cols.append((pi, tuple(colors)))
        else:
            elim.append((pi, next(P for P in paths if len(P) == D+1)))
    def output(pi, inp):
        z = [None]*c
        for i, j in enumerate(pi):
            z[j] = inp[i]
        return tuple(z)
    for i, (pi, inp) in enumerate(cols):
        target = output(pi, inp)
        for j, (sigma, _) in enumerate(cols):
            if output(sigma, inp) == target:
                check(j >= i, (pi, sigma, inp))
    checks = 0
    if c <= 5:
        for pi, S in elim:
            alt = []
            for T in permutations(S):
                a = list(pi)
                for i, j in zip(S, T):
                    a[i] = pi[j]
                sign = (-1)**sum(x > y for i, x in enumerate(T) for y in T[i+1:])
                check(tuple(a) <= pi, (pi, S, T))
                alt.append((tuple(a), sign))
            for inp in product(range(D), repeat=c):
                counts = Counter()
                for sigma, sign in alt:
                    counts[output(sigma, inp)] += sign
                check(all(v == 0 for v in counts.values()), (pi, S, inp, counts))
                checks += 1
    print("integral c,D", c, D, "unit minor", len(cols), "of", factorial(c),
          "elimination word checks", checks)

class Residue:
    """F_p, F_25 and F_27 using T^2-2 or T^3-T-1 in extensions."""

    def __init__(self, p, h):
        check(h == 1 or (h, p) in {(2, 5), (3, 3)}, (p, h))
        self.p, self.h, self.q = p, h, p**h
        self.zero = (0,)*h
        self.one = (1,)+(0,)*(h-1)
        self.elements = list(product(range(p), repeat=h))
        for g in self.elements:
            if g == self.zero:
                continue
            self.log, v = {}, self.one
            for i in range(self.q-1):
                self.log[v] = i
                v = self.mul(v, g, p)
            if len(self.log) == self.q-1:
                self.g = g
                check(v == self.one, "primitive")
                return
        raise ValueError("no generator")

    def add(self, a, b):
        return tuple((x+y) % self.p for x, y in zip(a, b))

    def mul(self, x, y, M):
        if self.h == 1:
            return (x[0]*y[0] % M,)
        if self.h == 2:
            a, b = x
            u, v = y
            return ((a*u+2*b*v) % M, (a*v+b*u) % M)
        a, b, c = x
        u, v, w = y
        i, j = b*w+c*v, c*w
        return ((a*u+i) % M, (a*v+b*u+i+j) % M, (a*w+b*v+c*u+j) % M)

    def power(self, x, m, M):
        t = self.one
        while m:
            if m & 1:
                t = self.mul(t, x, M)
            x = self.mul(x, x, M)
            m //= 2
        return t

    def trace(self, x):
        t = self.zero
        for _ in range(self.h):
            t = self.add(t, x)
            x = self.power(x, self.p, self.p)
        check(not any(t[1:]), ("trace", t))
        return t[0]


def affine_count(R, n, d, k):
    v = {R.zero: 1}
    for e in [d]*(n+1)+[k]:
        pows = Counter(R.power(x, e, R.p) for x in R.elements)
        new = Counter()
        for x, c in v.items():
            for y, t in pows.items():
                new[R.add(x, y)] += c*t
        v = new
    return v[R.zero]


def divide(A, B):
    work = A.copy()
    check(B[-1] == 1, "monic")
    quot = [0]*(len(A)-len(B)+1)
    for i in reversed(range(len(quot))):
        v = quot[i] = work[i+len(B)-1]
        for j, x in enumerate(B):
            work[i+j] -= v*x
    check(not any(work), ("polynomial remainder", A, B, work))
    return quot


def cyclotomic(d):
    poly = [-1]+[0]*(d-1)+[1]
    for e in range(1, d):
        if d % e == 0:
            poly = divide(poly, cyclotomic(e))
    return poly


def fermat(n, k, b, p, h=1):
    R = Residue(p, h)
    q, d, s = R.q, k*b, n+1
    check((q-1) % d == 0, (p, h, d))
    # Product of Gauss sums in the integral additive/multiplicative
    # group algebra before quotienting by cyclotomic relations.
    gauss = {}
    for w in range(1, d):
        gauss[w] = Counter(((-w*j) % d, R.trace(x))
                           for x, j in R.log.items())

    def multiply(U, V):
        out = Counter()
        for (a, b0), value in U.items():
            for (c, e), coeff in V.items():
                out[((a+c) % d, (b0+e) % p)] += value*coeff
        return out

    # Embed the chosen d-th root of unity using its Teichmueller lift.
    L = (n+2)*h
    M = p**L
    z = R.power(R.g, (q-1)//d * q**L, M)
    check(R.power(z, d, M) == R.one, ("lift", z, M))
    zp = [R.power(z, i, M) for i in range(d)]
    val2 = [0]*k
    traces = [0]*d
    num, distinct = 0, 0
    for v in combinations_with_replacement(range(1, d), s):
        r = (-sum(v)) % d
        if r == 0 or r % b:
            continue
        mult = factorial(s)//prod(factorial(t) for t in Counter(v).values())
        U = {(0, 0): 1}
        words = v + (r,)
        for x in words:
            U = multiply(U, gauss[x])
        # Nonzero additive frequencies contribute equally by scaling.
        for i in range(d):
            check(all(U[i, j] == U[i, 1] for j in range(2, p)), (words, i))
        coeffs = [U[i, 0]-U[i, 1] for i in range(d)]
        # The Gauss product is divisible by q in the cyclotomic
        # ring, though the raw group-ring coefficients need not be.
        if h == 2 and (p+1) % d == 0:
            # Quotient of a Hermitian hypersurface. Every eigenvalue
            # before the cohomological sign must be p^n.
            net = coeffs.copy()
            net[0] -= q*p**n
            divide(net, cyclotomic(d))
        for i, v0 in enumerate(coeffs):
            traces[i] += mult*v0
        t = [sum(v0*a[j] for v0, a in zip(coeffs, zp)) % M for j in range(h)]
        check(any(t), ("precision", words, p, h))
        val = -h
        while all(y % p == 0 for y in t):
            val += 1
            t = [y//p for y in t]
        predicted = sum(sum((pow(p, u, d)*x) % d for x in words)//d - 1
                        for u in range(h))
        check(val == predicted, (words, val, predicted))
        val2[r//b] += mult*(2*val - n*h)
        num += mult
        distinct += 1
    D, c, w = hodge(n, k, b)
    check(num == (k-1)*D, ("rank", n, k, b, num))
    for j in range(1, k):
        pred = sum(w[pow(p, u, k)*j % k] for u in range(h))
        check(val2[j] == pred, ("determinant", k, b, j, val2, pred))
    aff = affine_count(R, n, d, k)
    extra, rem = divmod(aff-q**(n+1), q-1)
    check(not rem, (aff, q))
    # Compare in the actual cyclotomic ring, including composite d.
    traces[0] -= extra*q
    divide(traces, cyclotomic(d))
    print("Fermat n,k,b,q", n, k, b, q, "Jacobi orbits", distinct, "lines", num,
          "primitive trace", (-1)**n * extra, "twice valuations", val2[1:])


if __name__ == "__main__":
    hodge_tests()
    for c, D in [(4, 1), (5, 2), (5, 3), (6, 3), (7, 2)]:
        straightening(c, D)
    for args in [(4, 3, 1, 7), (4, 3, 2, 7), (4, 3, 2, 13), (4, 5, 1, 11),
                 (4, 5, 1, 31), (4, 5, 2, 11), (4, 7, 1, 29), (3, 3, 2, 7),
                 (3, 3, 1, 5, 2), (3, 3, 2, 5, 2),
                 (3, 13, 1, 3, 3), (4, 13, 1, 3, 3)]:
        fermat(*args)
