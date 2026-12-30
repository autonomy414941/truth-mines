"""Finite consistency tests for the formulas in the research note."""

from collections import Counter
from itertools import product
from math import comb, prod


def check(statement, *context):
    if not statement:
        raise RuntimeError(context)


def test_support(limit):
    counts = Counter()
    for d in range(1, limit + 1):
        for j in range(1, 2*d):
            i = 2*d-j-1
            for a in range(d+1):
                for e in range(d):
                    if 2*e < i:
                        continue
                    u = 2*e-i
                    twist = d-e
                    required_step = max(0, a+1-twist)
                    check(u+2*twist == j+1, d, j, e)
                    check(e-required_step <= d-a-1, d, j, a, e)
                    check((e+1 <= d-a) == (twist >= a+1), d, j, a, e)
                    counts['open'] += 1
            if j > d:
                continue
            for r in range(1, j+1):
                b = r-1
                top = d-2-b
                for e in range(top+1):
                    u = 2*e-(i-b)
                    extra = top-e
                    twist = d-e
                    check(u+2*extra == j-r-2, d, j, r, e)
                    check(twist == r+1+extra, d, j, r, e)
                    check(u+2*twist == j+r, d, j, r, e)
                    if j < r+2:
                        check(u < 0, d, j, r, e)
                    counts['singular'] += 1
    return counts


def test_nori(limit):
    count = 0
    for n in range(2, limit + 1):
        k = n+1
        i = n-1
        check(k < 2*n, n)
        for a in range(i+1):
            c, u = n-a, 2*a-i
            check(u == k-2*c and u <= a, n, a)
            for v in range(u):
                check(2*c+2*v+1 <= 2*n-1, n, a, v)
                count += 1
    return count


def multiply(first, second):
    """Multiplication in the Chow ring of a product of projective lines."""
    ans = Counter()
    for u, cu in first.items():
        for v, cv in second.items():
            if not u & v:
                ans[u | v] += cu*cv
    return {u: cu for u, cu in ans.items() if cu}


def test_delta(limit):
    delta, ample = {0: 1}, {}
    for r in range(1, limit+1):
        x, y = 1 << (2*r-2), 1 << (2*r-1)
        delta = multiply(delta, {x: 1, y: -1})
        ample.update({x: 1, y: 1})
        check(len(delta) == 2**r, r)
        check(all(u.bit_count() == r and abs(c) == 1
                  for u, c in delta.items()), r)
        check(not multiply(delta, ample), r)
        # Squaring by pairing complementary monomials.
        top = (1 << (2*r))-1
        check(sum(c*delta[top ^ u] for u, c in delta.items()) == (-2)**r, r)
    return len(delta)


def test_extensions(limit):
    count = Counter()
    for j in range(2, limit+1):
        for r in range(2, j+1):
            k = j-r+2
            for start in (1, 2):
                # start=1 for the whole weight, start=2 for its flag kernel.
                m = k-2*start
                for h in range(m//2+1):
                    b = m-2*h
                    pairs = h+start
                    check(b+2*pairs == k and pairs >= start, b, pairs, k)
                    degree, weight, shift = k-1, k, start
                    for z in range(r-1):
                        degree += 1
                        weight += 2
                        shift += 1
                        check(m+2*shift == weight, j, r, h, z)
                        check(weight-degree == z+2, j, r, h, z)
                    check((degree, weight, shift) == (j, j+r, r+start-1), j, r, h)
                    count[start] += 1
    return count


def test_punctures(bound):
    count = 0
    for d in range(1, bound+1):
        for holes in product((1, 2, 4), repeat=d):
            # Dimensions in degree j and weight w from Kunneth.
            h = Counter({(0, 0): 1})
            for l in holes:
                step = h.copy()
                for (j, w), c in h.items():
                    step[j+1, w+2] += (l-1)*c
                h = +step
            check(all(w == 2*j for j, w in h), d, holes)
            check(sum(h.values()) == prod(holes), holes)
            check(sum((-1)**j*c for (j, w), c in h.items()) ==
                  prod(2-l for l in holes), holes)
            if len(set(holes)) == 1:
                for j in range(d+1):
                    check(h[j, 2*j] == comb(d, j)*(holes[0]-1)**j, holes, j)
            count += 1
    return count


if __name__ == '__main__':
    print("support and boundary", dict(test_support(30)))
    print("relative Gysin components", test_nori(80))
    print("last primitive product, nonzero coefficients", test_delta(14))
    print("extensions by initial step", dict(test_extensions(45)))
    print("punctured products", test_punctures(8))
