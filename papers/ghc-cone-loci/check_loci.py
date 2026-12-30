"""Numerical and algebraic checks for cone and arrangement loci."""

from functools import lru_cache
from math import comb


def check(condition, where):
    if not condition:
        raise ArithmeticError(where)


def h(n, k):
    return comb(n + k, n)


def primitive(d, m):
    value, rem = divmod((d - 1) ** (m + 2) + (-1) ** m * (d - 1), d)
    check(not rem, ("not integral", d, m))
    return value


def codim(n, d, r):
    return h(n - r, d) - h(n - 2 * r, d) - r * (2 * n + 2 - 3 * r)


def arr(r, d, t):
    return h(r + 1, d) - h(r + 1, d - t) - t * (r + 1) - r * (r + 2)


def ci(v, d, k):
    """Coefficient of t^k in (1 + t + ... + t^(d-2))^v."""
    return sum((-1) ** i * comb(v, i) * h(v - 1, k - i * (d - 1))
               for i in range(k // (d - 1) + 1))


def bounds():
    count = 0
    for n in range(4, 96):
        for d in range(3, 14):
            m = n - 1
            for r in range(1, m // 2 + 1):
                mu = m - 2 * r
                q = mu + 2
                a = codim(n, d, r)
                check(a == ci(q + r, d, d) - ci(q, d, d) > 0, ("ci", n, d, r))
                check(primitive(d, m) > 2 * primitive(d, mu), ("rank", n, d, r))
                if mu:
                    cz = (n - 2 * r) // d
                    w = mu - 2 * cz
                    e = (cz + 1) * d - q
                    check(0 <= e < d, ("e", n, d, r))
                    check(q * (d - 2) == 2 * e + w * d >= e + d - 1, ("s", n, d, r))
                    check((w == 0) == (d == 3 and mu == 2), ("level", n, d, r))
                    check(e + r * (d - 2) + w * d >= d, ("top", n, d, r))
                    s0 = r + cz - n // d
                    if s0:
                        start = (s0 * d - n % d + d - 3) // (d - 2)
                        check(start <= r and start + (n - 2 * start) // d == n // d + s0,
                              ("increase", n, d, r))
                else:
                    check(a - arr(r, d, d - 1) == r * (d - 2), ("arr", n, d, r))
                    check(0 < arr(r, d, 2) <= arr(r, d, d - 1), ("sign", n, d, r))
                count += 1
    return count


def table():
    for n, d, r, mu, c, b, p, a in [
        (4, 3, 1, 1, 1, 1, 2, 3),
        (5, 3, 1, 2, 1, 2, 6, 6),
        (7, 4, 2, 2, 1, 2, 21, 71),
        (10, 5, 4, 1, 2, 4, 12, 401),
        (11, 5, 4, 2, 2, 4, 52, 688),
        (12, 5, 5, 1, 2, 5, 12, 716),
        (18, 3, 7, 3, 6, 8, 10, 210),
    ]:
        check((n - 1 - 2 * r, n // d, r + (n - 2 * r) // d,
               primitive(d, mu), codim(n, d, r)) == (mu, c, b, p, a), (n, d, r))


@lru_cache(None)
def exps(bounds, k):
    """Exponents of fixed total degree with inclusive upper bounds."""
    if not bounds:
        return ((),) if k == 0 else ()
    return tuple((i,) + mon for i in range(min(bounds[0], k) + 1)
                 for mon in exps(bounds[1:], k - i))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y))


def compatibility(d, q, e, a):
    """Solve W(hP) = hU(P) entry by entry, with zero as an extra node."""
    bd = (d - 2,) * q
    target = exps(bd, e + d - a)
    parent = {None: None}

    def root(x):
        if x not in parent:
            parent[x] = x
        y = x
        while parent[y] != y:
            y = parent[y]
        while parent[x] != x:
            parent[x], x = y, parent[x]
        return y

    def join(x, y):
        first, second = root(x), root(y)
        if first != second:
            parent[first] = second

    for p in exps(bd, e):
        for u in exps(bd, e - a):
            root(("U", p, u))
    for w in exps(bd, e + d):
        for v in target:
            root(("W", w, v))
    for p in exps(bd, e):
        for f in exps(bd, d):
            w = add(p, f)
            for v in target:
                u = subtract(v, f)
                join(("W", w, v) if max(w) <= d - 2 else None,
                     ("U", p, u) if min(u) >= 0 else None)
    dimension = len({root(x) for x in parent}) - 1
    check(dimension == int(a == 0), ("compatibility", d, q, e, a, dimension))
    return len(parent) - 1


def rigidity():
    cases = entries = 0
    for d, q in [(3, 3), (3, 5), (3, 6), (3, 7), (4, 3), (4, 4),
                 (4, 5), (5, 3), (5, 4), (6, 3), (7, 3)]:
        top = min(d - 1, (q * (d - 2) - d) // 2)
        for e in range(top + 1):
            for a in range(e + 1):
                entries += compatibility(d, q, e, a)
                cases += 1
    return cases, entries


FIELD = 101


def rref(rows, n):
    """Reduced row echelon basis over the prime field."""
    mat = {}
    for v in rows:
        x = list(v)
        for i in sorted(mat):
            if x[i]:
                x = [(a - x[i] * b) % FIELD for a, b in zip(x, mat[i])]
        i = next((j for j in range(n) if x[j]), None)
        if i is not None:
            c = pow(x[i], -1, FIELD)
            x = [a * c % FIELD for a in x]
            for j, y in list(mat.items()):
                if y[i]:
                    mat[j] = [(a - y[i] * b) % FIELD for a, b in zip(y, x)]
            mat[i] = x
    return mat


def null(rows, n):
    mat = rref(rows, n)
    for i in range(n):
        if i in mat:
            continue
        x = [0] * n
        x[i] = 1
        for j, row in mat.items():
            x[j] = (-row[i]) % FIELD
        yield x


def planes(r, d, t, common):
    """Work in the degree d part of T, with normal forms x_i^(d-1)."""
    bound = (d - 2,) * r + (d, d)
    mons = exps(bound, d)
    n = len(mons)
    factors = [([0] * r if common else [pow(j, i + 2, FIELD) for i in range(r)])
               + [1, j] for j in range(1, d + 1)]

    def span(ids):
        for start in exps(bound, d - len(ids)):
            p = {start: 1}
            for j in ids:
                new = {}
                for u, a in p.items():
                    for k, c in enumerate(factors[j]):
                        if c and u[k] < bound[k]:
                            w = u[:k] + (u[k] + 1,) + u[k + 1:]
                            new[w] = (new.get(w, 0) + c * a) % FIELD
                p = new
            yield [p.get(x, 0) for x in mons]

    rhs = list(span(range(t)))
    equations = []
    for j in range(t):
        others = list(span([i for i in range(d) if i != j]))
        rhs.extend(others)
        equations.extend(null(list(span([j])) + others, n))
    inter = len(rref(equations, n))
    image = n - len(rref(rhs, n))
    check(inter == image == arr(r, d, t), ("planes", r, d, t, common, inter, image))
    return n


def arrangements():
    cases = cols = 0
    for r, d in [(2, 3), (2, 4), (2, 5), (2, 6), (3, 3), (3, 4), (4, 3), (5, 3)]:
        for t in range(2, d):
            for common in (True, False):
                cols += planes(r, d, t, common)
                cases += 1
    return cases, cols


if __name__ == "__main__":
    table()
    print("Bounds and complete intersections:", bounds())
    print("Compatibility systems and variables:", rigidity())
    print("Arrangement systems and total columns:", arrangements())
