"""Finite consistency checks for the partial-support argument.

All enumerations use integer arithmetic. These do not test algebraicity.
Run with Python 3.10 or later, with or without -O.
"""

from itertools import combinations_with_replacement as multisets, product
from math import comb, prod


def need(test, *data):
    if not test:
        raise ArithmeticError(data)


def cyclic_codes(e):
    """Generate all binary subspaces fixed by cyclic coordinate rotation."""
    seen = {frozenset({0})}
    stack = list(seen)
    while stack:
        space = stack.pop()
        yield space
        for x in range(1, 1 << e):
            if x in space:
                continue
            span = set(space)
            for _ in range(e):
                span |= {a ^ x for a in span}
                x = (x >> 1) | ((x & 1) << (e - 1))
            span = frozenset(span)
            if span not in seen:
                seen.add(span)
                stack.append(span)


def test_cubes():
    cuts = orbits = codes = 0
    for e in range(1, 7):
        n = 1 << e
        by_dir = [[(a, a ^ (1 << i)) for a in range(n)
                   if (a >> i) & 1 == 0] for i in range(e)]
        if e <= 4:
            smallest = e * n
            for mask in range(1, (1 << n) - 1):
                size = sum(((mask >> a) ^ (mask >> b)) & 1
                           for edges in by_dir for a, b in edges)
                smallest = min(smallest, size)
                cuts += 1
            need(smallest == e, "cut", e)
        for space in cyclic_codes(e):
            codes += 1
            r = len(space).bit_length() - 1
            need(len(space) == 1 << r, e, space)
            for edges in by_dir:
                todo = set(edges)
                while todo:
                    a, b = min(todo)
                    orb = {tuple(sorted((a ^ mask, b ^ mask))) for mask in space}
                    need(orb <= todo and len(orb) == 1 << min(r, e - 1),
                         "orbit", e, r, orb)
                    todo -= orb
                    orbits += 1
        for d in range(3, 11):
            dim = 1 << (d * e - 1)
            p = 1 << (e * ((d - 1) // 2))
            count = 1 if d % 2 else n
            h, rem = divmod(dim, count * p)
            need(rem == 0 and h > 0, "multiplicity", d, e)
            retained = (h * e * p if d % 2 else
                        h * sum(2 * p for edges in by_dir for _ in edges))
            need(retained == e * dim, "dimension", d, e)
    print(f"Cubes: {cuts} cuts, {codes} reversal groups, {orbits} edge orbits")


def test_grids():
    total = 0
    for e in range(1, 5):
        for d in range(1, 9):
            vertices = list(product(range(d + 1), repeat=e))
            weights = {a: prod(comb(d, j) for j in a) for a in vertices}
            need(sum(weights.values()) == 1 << (d * e), "total dimension")
            dim = sum(weights[a] * sum((k > 0) + (k < d) for k in a)
                      for a in vertices)
            need(dim == 2 * e * ((1 << d) - 1) * (1 << (d * (e - 1))),
                 "retained", e, d, dim)
            # Test one direction. Cyclic symmetry makes all directions equivalent.
            edges = {a: weights[a] + weights[(a[0] + 1,) + a[1:]]
                     for a in vertices if a[0] < d}
            need(sum(edges.values()) * e == dim, "edge sum", e, d)
            for space in cyclic_codes(e):
                r = len(space).bit_length() - 1
                s = min(r, e - 1) if d % 2 else r
                seen = set()
                for a in edges:
                    if a in seen:
                        continue
                    orb = {tuple(d - x - (i == 0) if (mask >> i) & 1 else x
                                 for i, x in enumerate(a)) for mask in space}
                    need(not (orb & seen), "overlap", a)
                    need(all(edges[b] == edges[a] for b in orb), "weight", a)
                    need(sum(edges[b] for b in orb) >= (d + 1) * (1 << s),
                         "missing weight", d, e, space, a)
                    seen |= orb
                    total += 1
                need(seen == set(edges), "cover", d, e)
    print(f"CM grids: {total} weighted orbits, d <= 8, e <= 4")


def exterior(basis, j, wedge):
    if ((basis >> j) & 1) == wedge:
        return 0, basis
    parity = (basis & ((1 << j) - 1)).bit_count() % 2
    return (-1) ** parity, basis ^ (1 << j)


def test_contractions():
    tested = 0
    for d in range(1, 11):
        for b in range(1 << d):
            k = b.bit_count()
            for wedge in (False, True):
                value = 0
                for i in range(d):
                    x, m = exterior(b, i, wedge)
                    y, c = exterior(m, i, not wedge)
                    if x:
                        need(c == b and x * y == 1, b, i, wedge)
                    value += x * y
                need(value == (d - k if wedge else k), d, k, value)
            # Clifford generators on the full exterior algebra, E_i + I_i.
            def cliff(v, i):
                x = exterior(v, i, True)
                return x if x[0] else exterior(v, i, False)
            for i in range(d):
                for j in range(i, d):
                    x, m = cliff(b, i)
                    y, c = cliff(m, j)
                    z, n = cliff(b, j)
                    t, f = cliff(n, i)
                    need(c == f and x*y + z*t == 2*(i == j), b, i, j)
            tested += 1
    print(f"Exterior contractions and Clifford relations: {tested} basis states")


def test_paths():
    checked = 0
    # Use twice the highest weights to avoid half-integers.
    for degree in range(9):
        values = range(-degree, degree + 1, 2)
        for rank in range(1, 6):
            for rev in multisets(values, rank):
                lam = rev[::-1]
                for kind in ("GL", "B", "D"):
                    if kind == "B" and lam[-1] < 0:
                        continue
                    if kind == "D" and (rank < 2 or lam[-2] < abs(lam[-1])):
                        continue
                    flip = kind == "D" and lam[-1] < 0
                    target = lam[:-1] + (-lam[-1],) if flip else lam
                    quotas = [(x + degree) // 2 for x in target]
                    partial = [0] * rank
                    for step in range(1, degree + 1):
                        v = [1 if step <= a else -1 for a in quotas]
                        if flip:
                            v[-1] *= -1
                        partial = [a + b for a, b in zip(partial, v)]
                        need(partial == sorted(partial, reverse=True), lam, step)
                        if kind == "B":
                            need(partial[-1] >= 0, lam, step)
                        if kind == "D":
                            need(partial[-2] >= abs(partial[-1]), lam, step)
                    need(tuple(partial) == lam, "endpoint", lam)
                    checked += 1
    print(f"Dominant spin paths: {checked} targets, degree <= 8, rank <= 5")


if __name__ == "__main__":
    test_cubes()
    test_grids()
    test_contractions()
    test_paths()
