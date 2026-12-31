"""Check (3), (4), (11) in the full permutation lattices by DVR elimination."""

from itertools import combinations, product


def v(a, p):
    assert a
    d = 0
    while not a % p:
        a //= p
        d += 1
    return d


def index(columns, p, prec=38):
    """Sum of the Smith valuations. Failure to see the last pivot is fatal."""
    mod = p**prec
    a = [[x % mod for x in row] for row in zip(*columns)]
    length = 0
    while a:
        u = mod
        for i, row in enumerate(a):
            for j, x in enumerate(row):
                if x and (u == mod or x % u):
                    u, ri, cj = p**v(x, p), i, j
                    if u == 1:
                        break
            if u == 1:
                break
        assert u < mod
        length += v(u, p)
        pivot = a.pop(ri)
        inv = pow(pivot.pop(cj) // u, -1, mod)
        for row in a:
            x = row.pop(cj)
            if x:
                assert x % u == 0
                factor = (x // u) * inv % mod
                row[:] = [(y - factor*z) % mod for y, z in zip(row, pivot)]
    return length


def test(p, factors, gam, transverse, roots, precision):
    """f=1+X-gamma and each s_j-1. factors are logs of cyclic orders."""
    orders = [p**h for h in factors]
    group = list(product(*(range(q) for q in orders)))
    pos = {g: j for j, g in enumerate(group)}
    size = len(group)
    m = len(roots)
    assert len(precision) == m and len(set(roots)) == m

    def add(z, w):
        return tuple((i+j) % q for i, j, q in zip(z, w, orders))

    def cycles(z):
        g, out = group[0], []
        while g not in out:
            out.append(g)
            g = add(g, z)
        return out

    kernel, hs = {group[0]}, []
    for t in transverse:
        hs.append(v(len(cycles(t)), p))
        kernel = {add(g, u) for u in cycles(t) for g in kernel}
    assert len(kernel) == p**sum(hs)
    assert {add(g, u) for u in cycles(gam) for g in kernel} == set(group)
    h = sum(hs)
    d = [v(x, p) for x in roots]
    assert min(d) > 0
    e = [a - sum(min(a, j) for j in hs) for a in d]
    c = [u+a for u, a in zip(e, precision)]
    w = max(0, sum(d)-h)
    shift = max(0, -min(e))
    # Clear all denominators simultaneously. Use X^j times every translate
    # of every generator, with j < m by reduction modulo the root polynomial.
    cols = []
    for j in range(m):
        for g in group:
            for k, t in enumerate([gam] + transverse):
                a = [0]*(size*m)
                for i, x in enumerate(roots):
                    scalar = p**shift * x**j
                    a[i*size + pos[g]] += scalar * (1 + x if k == 0 else 1)
                    a[i*size + pos[add(g, t)]] -= scalar
                cols.append(a)

    def lines(values):
        return [[p**(z+shift) if j//size == i else 0 for j in range(size*m)]
                for i, z in enumerate(values)]

    def vand(idx):
        return sum(v(roots[i]-roots[j], p) for i, j in combinations(idx, 2))

    base = index(cols, p)
    M = lines(e)
    together = index(cols + M, p)
    assert base-together == vand(range(m)) + w - sum(e)
    losses = [index(cols+M[:i]+M[i+1:], p)-together for i in range(m)]
    assert losses == [min(a, w)-z for a, z in zip(d, e)]
    image = sum(precision) + together - index(cols+lines(c), p)
    assert image == max(sum(c[i] for i in I) - vand(I) - min(w, sum(d[i] for i in I))
                        for k in range(m+1) for I in combinations(range(m), k))
    print(f"p={p} |H|={size:2d} |H0|={len(kernel):2d} d={d} finite={e} "
          f"index={base-together} losses={losses} image={image}")


if __name__ == "__main__":
    for ns in [(2,), (6,), (2, 4), (2, 6, 8), (6, 18, 24, 54)]:
        test(3, [1], (0,), [(1,)], [41**n-1 for n in ns], [4]*len(ns))
    # Purely cyclotomic, disjoint, nonsplit, and several independent directions.
    test(3, [2], (1,), [], [3, 15, 27], [0, 4, 2])
    test(3, [2], (0,), [(1,)], [3, 15, 27], [1, 0, 2])
    test(3, [2], (1,), [(3,)], [3, 6, 9, 30], [3, 5, 0, 4])
    test(3, [1, 1], (0, 0), [(1, 0), (0, 1)], [3, 9, 30], [1, 6, 3])
    test(3, [2, 1], (1, 1), [(3, 0), (0, 1)], [3, 9, 30], [3, 6, 4])
    test(3, [1, 1, 1], (0, 0, 0), [(1, 0, 0), (0, 1, 0), (0, 0, 1)],
         [3, 6, 24], [4, 5, 3])
    test(5, [2], (1,), [(5,)], [5, 35, 505], [7, 6, 5])
    test(5, [1, 1], (0, 0), [(1, 0), (0, 1)], [5, 25, 505], [4, 0, 3])
    test(7, [1], (0,), [(1,)], [7, 56, 343], [4, 6, 8])
