"""Fivefold checks. Euler and product routines from the companion flag note."""

from collections import defaultdict
from functools import lru_cache
from itertools import product, accumulate
from math import comb


def suffix(x):
    return list(accumulate(reversed(x)))[::-1]


def sizes(m):
    return tuple(v - (i == 0) - (i == len(m)-1) for i, v in enumerate(m))


def truncated(d, m, e):
    n = sizes(m)
    k = tuple(v - (i == len(m)-1) for i, v in enumerate(e))
    assert all(0 <= a <= b for a, b in zip(k, n))
    h = [0]*(sum(d)+1)
    table = {(0, 0): 1}
    need = 0
    for i in reversed(range(len(d))):
        need += d[i]
        new = defaultdict(int)
        for v, s in table.items():
            r, p = v
            for j in range(min(n[i]-k[i], sum(d)-r)+1):
                for q in range(max(0, need-r-j), min(k[i], sum(d)-r-j)+1):
                    new[r+j+q, p+j] += s * comb(n[i]-k[i], j) * comb(k[i], q)
        table = new
    for p in range(sum(d)+1):
        h[p] = table.get((sum(d), p), 0)
    return h


def negpow(a, s):
    return int(s == 0) if a == 0 else comb(a+s-1, s)


def euler_series(d, m, e):
    """Relative projective bundle Euler characteristics, including an extra term."""
    top = sum(d)+1
    table = {(0, 0): 1}
    for i in reversed(range(len(d))):
        a = m[i]-d[i]-(i == 0)
        new = defaultdict(int)
        for (z, deg), mult in table.items():
            for s in range(top-deg+1):
                c = mult * negpow(a, s)
                b = e[i]+s+z
                if not c or b <= d[i]:
                    continue
                if i:
                    for u in range(1, b-d[i]+1):
                        new[u, deg+s] += c*comb(b-u-1, d[i]-1)
                else:
                    new[0, deg+s] += c*comb(b-1, d[i])
        table = new
    h = [sum((-1)**j * comb(sum(m)-1, j) * table[0, p-j]
             for j in range(p+1)) for p in range(top+1)]
    assert h.pop() == 0
    return h


@lru_cache(None)
def arrangement_rank(d, m):
    """Inclusion-exclusion for the open part, using the generic ranks of subsets."""
    ec = 0
    for a in product(*(range(v+1) for v in m)):
        r, dim, c = 0, 1, 1
        for v, j, u in zip(d, a, m):
            dim += v
            r = min(dim, r+j)
            c *= (-1)**j * comb(u, j)
        ec += (dim-r)*c
    return (-1)**sum(d)*ec


def check(d, m, e):
    h = truncated(d, m, e)
    assert h == euler_series(d, m, e), (d, m, e, h)
    assert sum(h) == arrangement_rank(d, m) > 0
    a = [max(0, j+1-b) for j, b in zip(suffix(d), suffix(e))]
    assert next(i for i, x in enumerate(h) if x) == max(a)
    return h, a


# Exact coefficients in Z[z]/(z^2-z+1), z a primitive sixth root.
POWERS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c+b*d)


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def scale(a, x):
    return (a*x[0], a*x[1])


def evaluate(counts):
    x = (0, 0)
    for n, w in zip(counts, POWERS):
        x = add(x, scale(n, w))
    return x


def fermat(p, log):
    # Last coordinate one. Accumulate the other five by their sum.
    table = [(1, 0)] + [(0, 0)]*(p-1)
    for c in (5, 5, 3, 3, 3):
        nt = [(0, 0)]*p
        for j, x in enumerate(table):
            for a in range(1, p):
                k = (j+a) % p
                nt[k] = add(nt[k], mul(x, POWERS[c*log[a] % 6]))
        table = nt
    return table[-1]


def check_field(p, row1, row2):
    """Compare both affine descriptions, including the bilinear exponent."""
    g = next(a for a in range(2, p) if
             len({pow(a, j, p) for j in range(p-1)}) == p-1)
    log = [None]*p
    for j in range(p-1):
        log[pow(g, j, p)] = j % 6
    f = fermat(p, log)
    assert mul(f, (f[0]+f[1], -f[1])) == (p**4, 0)
    # A v = (-a-b-c,-a-2b-3c,a,b,c), Bx = (r,s,0,0,0).
    av = [(-a-b-c, -a-2*b-3*c, 3*(log[a]+log[b]+log[c]))
          for a, b, c in product(range(1, p), repeat=3)]
    left = right = (0, 0)
    good = nz = 0
    for j, k in product(range(p), repeat=2):
        ell = [(1+i*j+i*i*k) % p for i in range(5)]
        if 0 in ell:
            continue
        good += 1
        w = POWERS[sum(log[i] for i in ell) % 6]
        r, s = [(a+b*j+c*k) % p for a, b, c in (row1, row2)]
        cx = [0]*6
        for v, u, t in av:
            l1, l2 = (v+r) % p, (u+s) % p
            if l1 and l2:
                cx[(5*(log[l1]+log[l2])+t) % 6] += 1
        # y1=1, y2=u. Last dual letter -5 = 1 mod 6.
        cz = [0]*6
        for u in range(1, p):
            y = [1, u, 1+u, 1+2*u, 1+3*u, -r-u*s]
            if all(i % p for i in y):
                cz[sum(c*log[i % p] for c, i in zip((1, 1, 3, 3, 3, 1), y)) % 6] += 1
        x, z = evaluate(cx), evaluate(cz)
        assert scale(p, x) == mul(f, z)
        nz += x != (0, 0)
        left = add(left, mul(w, x))
        right = add(right, mul(w, z))
    assert good == p*p-4*p+6 and nz and left != (0, 0)
    assert scale(p, left) == mul(f, right)
    print("prime", p, "fibers", good, "nonzero", nz, "X", left, "F", f, "Z", right)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    d, m = (2, 3), (5, 5)
    b = (1,)*5 + (5, 5, 3, 3, 3)
    data = []
    for u in (1, 5):
        x = [u*j % 6 for j in b]
        assert all(x) and sum(x) % 6 == 0 and sum(x[:5]) % 6
        e = sum(x[:5])//6, (sum(x[5:])+5)//6
        h, scores = check(d, m, e)
        f = 5 - (sum(x[5:]) + (u*5 % 6))//6
        s = 2 if u == 1 else 0
        assert f+s == 3
        print(u, e, h, scores, f, s)
        data.append((h, scores))
    assert data == [([0, 0, 10, 18, 0, 0], [2, 0]),
                    ([0, 0, 18, 10, 0, 0], [0, 2])]
    general = 3 - 2*6 + comb(6, 2)
    triple = general-1
    special = comb(5, 2)
    rank = -((2-5-special)*general + special*triple)
    assert rank == arrangement_rank(d, m) == 28
    print("pencil rank", rank, "rational rank", 2*rank)
    for p in (7, 13, 19):
        check_field(p, (1, 3, 1), (3, 2, 5))


if __name__ == "__main__":
    main()
