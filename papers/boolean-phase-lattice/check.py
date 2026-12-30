"""Small exhaustive and seeded checks for the integral phase lattice.

A point or a monomial is a bit mask. The integer transform works over the
integers throughout, with no rank or floating point calculations.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from random import Random


def require(ok, details=None):
    if not ok:
        raise ArithmeticError(details)


def subsets(seq):
    for i in range(len(seq) + 1):
        yield from combinations(seq, i)


def mono(a, x):
    return int(a & x == a)


def v2(x):
    return (x & -x).bit_length()-1 if x else float("inf")


def mobius(n, v):
    c = list(v)
    for i in range(n):
        bit = 1 << i
        for s in range(1 << n):
            if s & bit:
                c[s] -= c[s ^ bit]
    return c


@cache
def phase(n, poly):
    return tuple(1 - 2*(sum(mono(a, x) for a in poly) % 2) for x in range(1 << n))


def cover_dictionary(H):
    covers = {}
    for subset in subsets(H):
        mask = 0
        for s in subset:
            mask |= s
        covers.setdefault(mask, subset)
    return covers


def family_check(n, H):
    covers = cover_dictionary(H)
    claimed = min(n - mask.bit_count() + len(u) for mask, u in covers.items())
    least = float("inf")
    checked = 0
    for p in subsets(H):
        v = phase(n, p)
        least = min(least, v2(sum(v)))
        for s, c in enumerate(mobius(n, v)):
            if c:
                require(s in covers and v2(c) >= len(covers[s]), (H, p, s, c))
        checked += 1
    require(least == claimed)
    # Reconstruct every weighted generator without taking any divisions.
    for s, u in covers.items():
        v = [0]*(1 << n)
        for p in subsets(u):
            sign = (-1)**len(p)
            for x, a in enumerate(phase(n, p)):
                v[x] += sign*a
        require(v == [mono(s, x) << len(u) for x in range(1 << n)])
    return checked


def denominator_histogram(n, d):
    H = [a for a in range(1 << n) if a.bit_count() <= d]
    covers = cover_dictionary(H)
    require(all(len(covers[a]) == (a.bit_count()+d-1)//d for a in range(1 << n)))
    hist = Counter()
    for f in range(1 << (1 << n)):
        tab = [(f >> x) & 1 for x in range(1 << n)]
        coeff = mobius(n, tab)
        j = max([0]+[len(covers[s])-v2(c) for s, c in enumerate(coeff) if c])
        hist[j] += 1
        require(j + v2(f.bit_count()) >= (n+d-1)//d)
        if f.bit_count() % 2:
            require(j == (n+d-1)//d)
        # Inversion over every input. Each multiplier must be an integer.
        out = [0]*(1 << n)
        for s, c in enumerate(coeff):
            if not c:
                continue
            mult, rem = divmod(c << j, 1 << len(covers[s]))
            require(rem == 0)
            for x in range(1 << n):
                out[x] += (mult << len(covers[s]))*mono(s, x)
        require(out == [b << j for b in tab])
    return dict(sorted(hist.items()))


def polynomial(n, d, rng):
    return tuple(x for x in range(1 << n) if x.bit_count() <= d and rng.getrandbits(1))


def adaptive(n, d, k, rng):
    # For each guessed prefix, the next test is an independent low-degree
    # polynomial. A last gate checks the output. Count both directly and by
    # the complete Fourier grid. All branches see the original n inputs.
    tree = [[polynomial(n, d, rng) for _ in range(1 << i)] for i in range(k+1)]
    direct = []
    for x in range(1 << n):
        prefix = 0
        for row in tree:
            bit = int(phase(n, row[prefix])[x] == -1)
            prefix = 2*prefix + bit
        direct.append(prefix & 1)
    numerator = [0]*(1 << n)
    for guess in range(1 << k):
        choices = 2*guess+1
        P = []
        for i, row in enumerate(tree):
            poly = row[choices >> (k+1-i)]
            bit = (choices >> (k-i)) & 1
            P.append((poly, bit))
        for I in subsets(list(range(k+1))):
            sign = (-1)**sum(P[i][1] for i in I)
            xor = set()
            for i in I:
                xor.symmetric_difference_update(P[i][0])
            vals = phase(n, tuple(sorted(xor)))
            require(v2(sum(vals)) >= (n+d-1)//d)
            for x, v in enumerate(vals):
                numerator[x] += sign*v
    require(numerator == [b << (k+1) for b in direct])
    require(v2(sum(direct)) + k+1 >= (n+d-1)//d)
    coeff = mobius(n, direct)
    deg = max([0]+[a.bit_count() for a, c in enumerate(coeff) if c % 2])
    require(deg <= (k+1)*d)
    return sum(direct) % 2


def bounds():
    checked = 0
    for n in range(1, 401):
        for d in range(1, n+1):
            checks = (n+d-1)//d
            masks = [((1 << min(d, n-i))-1) << i for i in range(0, n, d)]
            require(len(masks) == checks and sum(masks) == (1 << n)-1)
            if d >= 2:
                # Maximum coupled block u with sum_{1..d-1} binom(u,i) <= n-u.
                left, right = 0, n+1
                while right-left > 1:
                    mid = (left+right)//2
                    cost = 0
                    for i in range(1, min(d-1, mid)+1):
                        cost += comb(mid, i)
                        if cost > n-mid:
                            break
                    if cost <= n-mid:
                        left = mid
                    else:
                        right = mid
                if d <= n.bit_length():
                    require(left <= 2*(checks-1)+1)
            checked += 1
    return checked


def main():
    tested = 0
    for n in range(4):
        count = sum(family_check(n, H) for H in subsets(list(range(1 << n))))
        require(count == 3**(1 << n))
        print("all families", n, "phase/family pairs", count)
        tested += count
    print("total pairs", tested)
    for d in [1, 2, 3, 4]:
        print("all 4-variable functions", d, denominator_histogram(4, d))
    rng = Random(902)
    odd = sum(adaptive(n, d, k, rng) for n in range(1, 8) for d in (1, 2, 3, 4)
              for k in range(4) for _ in range(10))
    print("1120 adaptive grids, odd counts", odd)
    print("singleton block constructions", bounds())


if __name__ == "__main__":
    main()
