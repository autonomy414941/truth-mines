"""Integer checks for the rooted forest formula. Run with assertions enabled."""

from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, gcd


@lru_cache(None)
def children(parent):
    return {i: [v for v, a in enumerate(parent) if a == i]
            for i in range(-1, len(parent))}


def subtree_sums(P, a):
    ret = list(a)
    for v in reversed(range(len(P))):
        if P[v] >= 0:
            ret[P[v]] += ret[v]
    return ret


def profile(P, m, b, N):
    a = [n*j for n, j in zip(m, b)]
    f = [(-s) % N for s in subtree_sums(P, a)]
    if 0 in f or 0 in b:
        return None
    ch = children(P)
    vals = []
    for v, t in enumerate(a):
        j, r = divmod(t+f[v]-sum(f[u] for u in ch[v]), N)
        assert r == 0
        vals.append(j)
    return tuple(vals)


def pairs(a, b, limit):
    """Convolution in transfer amount and degree."""
    out = defaultdict(int)
    for (i, j), c in a.items():
        for (l, p), g in b.items():
            if j+p <= limit:
                out[i+l, j+p] += c*g
    return out


def inputs(P, tables, v, top):
    r = {(0, 0): 1}
    for u in children(P)[v]:
        r = pairs(r, tables[u], top)
    return r


def truncated(P, d, m, e):
    top = sum(d)
    tables = {}
    for v in reversed(range(len(P))):
        out = defaultdict(int)
        k = e[v]+len(children(P)[v])-1
        j = m[v]-e[v]
        assert k >= 0 and j >= 0 and k+j >= d[v]
        for (a, p), c in inputs(P, tables, v, top).items():
            for u in range(j+1):
                for q in range(k+1):
                    excess = a+u+q-d[v]
                    if excess >= 0 and (P[v] >= 0 or excess == 0):
                        out[excess, p+u] += c*comb(j, u)*comb(k, q)
        tables[v] = out
    h = inputs(P, tables, -1, top)
    return tuple(h.get((0, p), 0) for p in range(top+1))


def euler_series(P, d, m, e):
    top = sum(d)+1
    table = {}
    for v in reversed(range(len(P))):
        out = defaultdict(int)
        j = m[v]-d[v]
        for (a, p), c in inputs(P, table, v, top).items():
            for u in range(top-p+1 if j else 1):
                b = a+u+e[v]
                assert b > 0
                if b <= d[v]:
                    continue
                t = c*(comb(j+u-1, u) if j else 1)
                if P[v] < 0:
                    out[0, p+u] += t*comb(b-1, d[v])
                else:
                    for z in range(1, b-d[v]+1):
                        out[z, p+u] += t*comb(b-z-1, d[v]-1)
        table[v] = out
    r = inputs(P, table, -1, top)
    h = [sum((-1)**j * comb(sum(m), j) * r.get((0, p-j), 0)
             for j in range(p+1)) for p in range(top+1)]
    assert h.pop() == 0
    return tuple(h)


@lru_cache(None)
def independent_profiles(P, d):
    """All multiplicities of independent rows, using distinct columns."""
    ch = children(P)
    cap = list(d)
    for v, p in enumerate(P):
        if p >= 0:
            cap[v] += cap[p]
    ans = []
    for a in product(*(range(c+1) for c in cap)):
        excess = [0]*len(P)
        for v in reversed(range(len(P))):
            w = a[v]+sum(excess[u] for u in ch[v])-d[v]
            excess[v] = max(0, w)
        if all(not excess[u] for u in ch[-1]):
            ans.append((a, (-1)**(sum(a)+sum(d))))
    return ans


@lru_cache(None)
def arrangement_rank(P, d, m):
    """Inclusion-exclusion on the affine complement via a row matching."""
    ec = 0
    for a, mult in independent_profiles(P, d):
        for n, j in zip(m, a):
            mult *= comb(n, j)
        ec += mult
    return ec


@lru_cache(None)
def antichains(P):
    out = []
    for bits in product((0, 1), repeat=len(P)):
        if all(not x or s == 1 for x, s in zip(bits, subtree_sums(P, bits))):
            out.append(tuple(v for v, x in enumerate(bits) if x))
    return out

def check(P, d, m, e):
    h = truncated(P, d, m, e)
    assert h == euler_series(P, d, m, e), (P, d, m, e, h)
    assert sum(h) == arrangement_rank(P, d, m) > 0
    s = [r+1-t for r, t in zip(subtree_sums(P, d), subtree_sums(P, e))]
    ch = children(P)
    a = [0]*len(P)
    for v in reversed(range(len(P))):
        a[v] = max(s[v], sum(a[u] for u in ch[v]))
    first = next(i for i, j in enumerate(h) if j)
    assert first == sum(a[u] for u in ch[-1])
    steps = tuple(sum(s[v] for v in C) for C in antichains(P))
    assert first == max(steps)
    return h, steps


def orbit(P, d, m, b, N, show=False):
    if profile(P, m, b, N) is None:
        return None
    rows = []
    polys = {}
    for u in range(1, N):
        if gcd(u, N) != 1:
            continue
        e = profile(P, m, [u*j % N for j in b], N)
        h, steps = check(P, d, m, e)
        polys[u] = h
        rows.append(steps)
    for u, h in polys.items():
        assert polys[N-u] == h[::-1]
    H = min(map(max, rows))
    floors = list(map(min, zip(*rows)))
    G = max(floors)
    one = max(c for c, C in zip(floors, antichains(P)) if len(C) <= 1)
    separate = sum(max(0, min(row[i] for row in rows))
                   for i, C in enumerate(antichains(P)) if len(C) == 1)
    if show:
        print((P, d, m, b, N), polys, "rank", sum(h), "G", G, "H", H)
        print(dict(zip(antichains(P), zip(*rows))))
    return len(rows), G, H, one, separate


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    const = strong = 0
    for t in range(1, 5):
        for P in product(*(range(-1, v) for v in range(t))):
            ch = children(P)
            for d in product((1, 2), repeat=t):
                lo = tuple(j+(not ch[v]) for v, j in enumerate(d))
                for N in range(2, 6):
                    for plus in product((0, 1), repeat=t):
                        m = tuple(l+(len(ch[v])-1-l) % N + N*plus[v]
                                  for v, l in enumerate(lo))
                        n, G, H, one, _ = orbit(P, d, m, (1,)*t, N)
                        assert H == G
                        const += n
                        strong += int(G > one)
    print("constant evaluations", const, "inputs beating one subtree", strong)
    varied = gap = joint = 0
    for P in ((-1, 0, 0), (-1, 0, -1)):
        for d in ((1, 1, 1), (1, 1, 2), (1, 2, 2)):
            for extra in product(range(2), repeat=3):
                m = tuple(a+int(not children(P)[i])+w
                          for i, (a, w) in enumerate(zip(d, extra)))
                for N in range(3, 7):
                    for b in product(range(1, N), repeat=3):
                        r = orbit(P, d, m, b, N)
                        if r is None:
                            continue
                        n, G, H, one, sep = r
                        varied += n
                        gap += int(H > G)
                        if G > sep:
                            joint += 1
                            if joint == 1:
                                orbit(P, d, m, b, N, True)
    print("varied evaluations", varied, "gaps", gap,
          "joint above sum of all positive individual floors", joint)
    orbit((-1, 0, 0), (1, 6, 6), (10, 8, 8), (1, 1, 1), 3, True)


if __name__ == "__main__":
    main()
