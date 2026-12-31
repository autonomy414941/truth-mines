"""Independent calculation of the proper quotient defect.

Work in the tensor order on full support. For each group line compute
its norm matrix in a basis of the ideal. Saturate the row space, reduce
it modulo p, and intersect kernels. This checks the count without using
a degree bound for the projection tests. Standard library, assertions on.
"""
from math import comb, gcd
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions are required")


def action(p):
    """Multiplication by each power of zeta in the (zeta-1)-basis."""
    c = p-2
    top = [-comb(p, i+1) for i in range(c+1)]
    out = []
    for j in range(c+1):
        a = [int(i == j) for i in range(c+1)]
        cols = []
        for _ in range(p):
            cols.append([(i, x) for i, x in enumerate(a) if x])
            a = [x+y+a[-1]*z for x, y, z in zip(a, [0]+a, top)]
        assert a == [int(i == j) for i in range(c+1)]
        out.append(cols)
    return out


def norm_matrix(p, g, basis, shifts, single):
    ids = {a: i for i, a in enumerate(basis)}
    out = [[0]*len(basis) for _ in basis]
    for j, a in enumerate(basis):
        for k in range(p):
            choices = [single[i][k*h % p] for i, h in zip(a, g)]
            for term in product(*choices):
                i = ids[tuple(x for x, _ in term)]
                t = shifts[j]
                for _, v in term:
                    t *= v
                out[i][j] += t
    return out


def saturation(matrix, p, rank):
    """A basis mod p of the rational row space intersected with Z_p^n.

    In each surviving row remove common p-powers before taking a unit
    pivot. Elimination preserves the rational row space and the pivots
    are independent mod p. The rank is checked by counting characters.
    """
    size = len(matrix)
    for i in range(rank):
        h = next(j for j in range(i, size) if any(matrix[j]))
        matrix[h], matrix[i] = matrix[i], matrix[h]
        row = matrix[i]
        d = gcd(*row)
        row = [v//d for v in row]
        pivot = next(j for j, v in enumerate(row) if v % p)
        lead = row[pivot]
        for j in range(i+1, size):
            u = matrix[j]
            x = u[pivot]
            if x:
                v = [lead*a-x*b for a, b in zip(u, row)]
                z = gcd(*v)
                matrix[j] = [t//z for t in v] if z > 1 else v
        yield [v % p for v in row]
    assert all(not any(row) for row in matrix[rank:])


def test(p, r):
    c = p-2
    q = comb(r-1, 2)
    basis = list(product(range(p-1), repeat=r))
    # Basis of n^q has these p-power multipliers on the monomials.
    shifts = [p**max(0, (q-sum(a)+c)//(p-1)) for a in basis]
    single = action(p)
    pivots = {}
    count = 0
    for g in product(range(p), repeat=r):
        if not any(g) or next(i for i in g if i) != 1:
            continue
        count += 1
        rank = sum(sum(u*v for u, v in zip(a, g)) % p == 0
                   for a in product(range(1, p), repeat=r))
        if not rank:
            continue
        m = norm_matrix(p, g, basis, shifts, single)
        for row in saturation(m, p, rank):
            for j in sorted(pivots):
                b = row[j]
                if b:
                    row = [(x-b*y) % p for x, y in zip(row, pivots[j])]
            if any(row):
                j = next(i for i, v in enumerate(row) if v)
                inv = pow(row[j], -1, p)
                pivots[j] = [x*inv % p for x in row]
    assert count == (p**r-1)//(p-1)
    actual = [a for i, a in enumerate(basis) if i not in pivots]
    for i, a in enumerate(basis):
        if i not in pivots:
            assert shifts[i] == 1 and not any(row[i] for row in pivots.values())
    expected = []
    for a in basis:
        b = [c-v for v in a]
        if sum(b) < (r-1)*c-q and (sum(b) < c or
                (sum(b) == c and sum(v > 0 for v in b) >= 3)):
            expected.append(a)
    assert actual == expected
    print("p", p, "rank", r, "norms", count, "dimension", len(actual))


if __name__ == "__main__":
    for p, r in ((3, 3), (3, 4), (3, 5), (3, 6), (5, 3), (5, 4), (7, 3)):
        test(p, r)
