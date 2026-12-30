"""Finite consistency tests for the vertical support calculation.

The tests use integer and rational arithmetic. They do not certify any
of the support, spreading or mixed Hodge arguments.
"""
from fractions import Fraction as F
from itertools import product
from math import comb


def expect(left, right, tag):
    if left != right:
        raise ValueError((tag, left, right))


def flag():
    count = 0
    for s in range(1, 101):
        r = s - 1
        # The incidence has class b+l in the trivial P^s-bundle.
        # All surviving terms have the same b-degree, equal to i.
        for i in range(r + 1):
            result = 0
            for j in range(r + 1):
                result += (-1) ** j * (
                    (i + r - j == s) + (i + r - j + 1 == s)
                )
            expect(result, int(i == 0), (s, i))
            count += 1
    print("flag coefficients", count)


def add(*summands):
    out = {}
    for coefficient, polynomial in summands:
        for mask, c in polynomial.items():
            out[mask] = out.get(mask, 0) + coefficient * c
    return {mask: c for mask, c in out.items() if c}


def wedge(p, q):
    out = {}
    for u, a in p.items():
        for v, b in q.items():
            if u & v:
                continue
            swaps = sum(
                (v & ((1 << bit) - 1)).bit_count()
                for bit in range(u.bit_length()) if u & (1 << bit)
            )
            w = u | v
            out[w] = out.get(w, 0) + (-1) ** swaps * a * b
    return {mask: c for mask, c in out.items() if c}


def elliptic():
    # Order t1,t2,z1,z2. The maps are z+t and z-t.
    x, y, z, w = ({1 << i: 1} for i in range(4))
    a, b = [
        add((2, wedge(add((1, z), (s, x)), add((1, w), (s, y)))))
        for s in (1, -1)
    ]
    diag = add((1, a), (-1, b))
    expect(add((1, a), (1, b)), {3: 4, 12: 4}, "deleted divisor")
    expect(diag, {9: 4, 6: -4}, "diagonal tensor")
    expect(wedge(a, a), {}, "first ruling")
    expect(wedge(b, b), {}, "second ruling")
    expect(wedge(a, b), {15: 16}, "degree of finite map")
    expect(wedge(diag, diag), {15: -32}, "self intersection")
    for term, scalar in zip(
        ({0: 1}, a, b, wedge(a, b)), (0, F(1, 2), F(-1, 2), 0)
    ):
        mixed = {i: v for i, v in term.items() if i in (5, 6, 9, 10)}
        expect(mixed, add((scalar, diag)), "projection")
        for param in ({3: 1}, {12: 1}):
            expect(
                {i: v for i, v in wedge(term, param).items()
                 if i in (5, 6, 9, 10)}, {}, "parameter factor"
            )
    print("elliptic pullbacks and exterior products checked")


def multiply(a, b, bounds):
    out = {}
    for u, c in a.items():
        for v, d in b.items():
            w = tuple(x + y for x, y in zip(u, v))
            if all(x <= m for x, m in zip(w, bounds)):
                out[w] = out.get(w, 0) + c * d
    return out


def projection(d, n):
    # Variables are h, l_0, then triples u,v,l. Expand the defining
    # product and multiply by the testing class delta.
    bounds = (d, d) + (1, 1, 1) * n
    size = len(bounds)

    def linear(pairs):
        return {tuple(int(k == j) for k in range(size)): c for j, c in pairs}

    first = linear([(0, 1), (1, 1)] + [
        (2 + 3 * i + j, 1) for i in range(n) for j in (0, 1)
    ])
    data = {(0,) * size: 1}
    for _ in range(d):
        data = multiply(data, first, bounds)
    for i in range(n):
        k = 2 + 3 * i
        data = multiply(data, linear([(k, 2), (k + 1, 2), (k + 2, 1)]), bounds)
        data = multiply(data, linear([(k, 1), (k + 1, -1)]), bounds)
        data = {key: v for key, v in data.items() if v}

    # Independently expand the point incidence on X x S_X.
    size = 2
    point = {(0, 0): 1}
    for _ in range(d):
        point = multiply(point, linear([(0, 1), (1, 1)]), (d, d))
    count = 0
    for i in range(d + 1):
        expect(point[i, d - i], comb(d, i), "trace")
        for w in product(range(2), repeat=3 * n):
            # The monomial l_0^i times the given u,v,l powers.
            projected = 1
            for a, b, j in zip(w[::3], w[1::3], w[2::3]):
                projected *= (a - b) if j == 0 else 0
            comp = tuple(1 - x for x in w)
            for h in range(d + 1):
                value = data.get((h, d - i) + comp, 0)
                expected = ((-1) ** n * projected * point[i, d - i]
                            if h == i else 0)
                expect(value, expected, (d, n, h, i, w))
                count += 1
    return count


def dimensions():
    count = 0
    for d in range(1, 201):
        for j in range(1, d + 1):
            expect((d + 2) * j - j >= d + 1, True, "point incidence")
            expect(j * (j + 1) - j, j * j, "rank defect")
            count += 1
        for n in range(1, 51):
            picard = 1 + 1 + 2 * n + 1 + n * (2 * 2 + 2 * 2)
            expect(picard, 10 * n + 3, "rational example")
            expect((d + 2 * n) + (d + n) - (d + n), d + 2 * n, "total")
            expect((d + 2 * n) - (d + n), n, "fiber")
            for c in range(2, 15):
                expect(1 + c - 2 - (c - 1), 0, "exceptional shift")
            count += 1
    print("dimension and rank tests", count)


if __name__ == "__main__":
    flag()
    elliptic()
    print("projection coefficients", sum(
        projection(d, n)
        for n, maxd in ((1, 30), (2, 12), (3, 6), (4, 3))
        for d in range(1, maxd + 1)
    ))
    dimensions()
