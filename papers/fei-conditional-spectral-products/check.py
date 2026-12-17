"""Exact denominator checks for cell products in the three-bit cube."""
from functools import reduce
from math import gcd, prod


def need(condition):
    if not condition:
        raise ValueError("integer spectrum check failed")


def parity(x):
    return x.bit_count() & 1


def packed(x, mask):
    return sum((x >> j & 1) << r for r, j in enumerate(j for j in range(3) if mask >> j & 1))


def partitions(mask):
    if not mask:
        yield ()
        return
    sub = mask
    while sub:
        if sub & (mask & -mask):
            for tail in partitions(mask ^ sub):
                yield (sub,) + tail
        sub = (sub-1) & mask


def cells():
    for mask in range(1, 1 << 8):
        V = [x for x in range(8) if mask >> x & 1]
        if any((x ^ y ^ V[0]) not in V for x in V for y in V):
            continue
        free = next(s for s in range(8) if 1 << s.bit_count() == len(V)
                    and len({x & s for x in V}) == len(V))
        yield V, free


def check():
    maps = list(cells())
    checks, sharp = 0, 0
    for truth in range(256):
        w = [abs(sum((-1)**(parity(s & x) ^ (truth >> x & 1)) for x in range(8))) // 2
             for s in range(8)]
        for V, free in maps:
            vals = {x & free: w[x] for x in V}
            support = [x for x in vals if vals[x]]
            if not support:
                continue
            mass = sum(x*x for x in vals.values())
            for parts in partitions(free):
                marg, nontrivial = [], []
                for block in parts:
                    m = [sum(v*v for x, v in vals.items()
                             if packed(x, block) == j) for j in range(1 << block.bit_count())]
                    marg.append(m)
                    if sum(bool(v) for v in m) > 1:
                        nontrivial.append(block)
                if parts and any(v*v*mass**(len(parts)-1) !=
                                 prod(m[packed(x, block)] for m, block in zip(marg, parts))
                                 for x, v in vals.items()):
                    continue
                if not nontrivial:
                    continue
                r = 0
                for block in nontrivial:
                    labels = {x & block for x in support}
                    r += min(s.bit_count() for s in range(8)
                             if s & block == s and len({v & s for v in labels}) == len(labels))
                b = 3-free.bit_count()
                unit = 2**(3-b-r)
                need(all(vals[x] % unit == 0 for x in support))
                qs = []
                first = support[0]
                for block in nontrivial:
                    vec = [v for x, v in vals.items() if (x ^ first) & (free ^ block) == 0]
                    div = reduce(gcd, vec)
                    qs.append(sum((a//div)**2 for a in vec))
                need((mass//(unit*unit)) % prod(qs) == 0)
                need(prod(qs) <= 2**(2*(b+r-1)))
                checks += 1
                if b == 0 and all(q <= 4 for q in qs):
                    sharp += 1
    return checks, sharp


def sparse_slice_lattice_checks():
    count = 0
    for H, _ in cells():
        b = len(H).bit_length() - 1
        if 0 not in H or b == 0:
            continue
        chars = {tuple(parity(v & s) for v in H) for s in range(8)}
        reps = sorted({min(y ^ v for v in H) for y in range(8)})
        for truth in range(256):
            rows = [[sum((-1)**(phase ^ (truth >> (y ^ v) & 1))
                         for v, phase in zip(H, char)) for char in chars] for y in reps]
            s_max = max(sum(bool(w) for w in row) for row in rows)
            effective = max(1, s_max.bit_length()-1)
            unit = 1 << (b-effective+1)
            for row in rows:
                for w in row:
                    need(w % unit == 0)
                    count += 1
    return count


if __name__ == "__main__":
    print("Exact cell-budget checks and low-norm cases:", check())
    print("Exact sparse-slice lattice checks:", sparse_slice_lattice_checks())
