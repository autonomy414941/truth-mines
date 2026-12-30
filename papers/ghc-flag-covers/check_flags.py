"""Check the truncated binomial formula for flag covers with integer arithmetic."""

from collections import defaultdict
from functools import lru_cache
from itertools import product, accumulate
from math import comb, gcd


def suffix(x):
    return list(accumulate(reversed(x)))[::-1]


def sizes(m):
    return tuple(v - (i == 0) - (i == len(m)-1) for i, v in enumerate(m))


def transfers(m, b, N):
    """Block letters are constant b[i] in each block. Return the e_i."""
    a = 0
    out = []
    for v, c in zip(m, b):
        j, a = divmod(a+v*c, N)
        out.append(j)
        if not a and len(out) < len(m):
            return None
    return None if a else tuple(out)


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

def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    total = 0
    for t in range(1, 5):
        for d in product(range(1, 4), repeat=t):
            for a in product(range(3), repeat=t):
                # a counts letters in addition to the minimal possible numbers.
                m = tuple(v+j+(i == 0)+(i == t-1)
                          for i, (v, j) in enumerate(zip(d, a)))
                for N in range(2, 7):
                    e = transfers(m, (1,)*t, N)
                    if not e:
                        continue
                    opp = transfers(m, (N-1,)*t, N)
                    h, b = check(d, m, e)
                    g, c = check(d, m, opp)
                    assert g == h[::-1]
                    total += 2
    print("constant-letter tests", total)
    varied = 0
    gaps = 0
    for d in product(range(1, 3), repeat=2):
        for m in product(range(d[0]+1, 7), range(d[1]+1, 7)):
            for N in range(3, 8):
                for b in product(range(1, N), repeat=2):
                    if transfers(m, b, N) is None:
                        continue
                    data = []
                    for u in range(1, N):
                        if gcd(u, N) == 1:
                            e = transfers(m, [j*u % N for j in b], N)
                            _, steps = check(d, m, e)
                            data.append(steps)
                            varied += 1
                    if min(map(max, data)) > max(map(min, zip(*data))):
                        gaps += 1
    print("two-block tests", varied, "ordered inputs with gap", gaps)
    for d, m, b, N in [((1, 4, 5), (9, 4, 7), (1, 1, 1), 4),
                        ((1, 5, 6), (10, 6, 8), (1, 1, 1), 3),
                        ((1, 1), (4, 2), (1, 4), 6)]:
        for j in range(1, N):
            c = [j*u % N for u in b]
            if 0 in c or not transfers(m, c, N):
                continue
            h, steps = check(d, m, transfers(m, c, N))
            print(d, m, N, c, h, steps, sum(h))


if __name__ == "__main__":
    main()
