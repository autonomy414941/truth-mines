"""Finite calculations for BlockTransfer.md. Uses only the standard library."""
from itertools import product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

WITNESS = """
0160 0161 0163 0164 0166 0230 0231 0233 0234 0236
0320 0321 0323 0324 0326 1112 1123 1145 1156 1160
1213 1225 1230 1242 1266 1320 1333 1346 1352 1365
1415 1422 1436 1443 1450 1516 1532 1540 1555 1563
1610 1626 1635 2014 2024 2034 2044 2054 2064
""".split()


def field(q):
    # For q = 9 encode a + b i as a + 3 b, with i^2 = -1.
    def add(x, y):
        if q == 7:
            return (x+y) % 7
        return (x+y) % 3 + 3*((x//3 + y//3) % 3)

    def mul(x, y):
        if q == 7:
            return x*y % 7
        b, a = divmod(x, 3)
        d, c = divmod(y, 3)
        return (a*c-b*d) % 3 + 3*((a*d+b*c) % 3)

    neg = [next(y for y in range(q) if add(x, y) == 0) for x in range(q)]
    inv = [0]+[next(y for y in range(q) if mul(x, y) == 1)
               for x in range(1, q)]
    return add, mul, neg, inv


def certificate(q, m):
    add, mul, neg, inv = field(q)

    def good(g):
        a, b, c, d = g
        tr = add(a, d)
        return (add(mul(a, d), neg[mul(b, c)]) == 1
                and mul(tr, tr) != add(add(1, 1), add(1, 1)))

    def row(g):
        a, b, c, d = g
        values = []
        for j in range(m+1):
            coeffs = [1]
            for u, v in [(a, c)]*(m-j)+[(b, d)]*j:
                coeffs = [add(mul(u, x), mul(v, y))
                          for x, y in zip(coeffs+[0], [0]+coeffs)]
            values.extend(coeffs)
        return values

    if q == 7:
        group = [tuple(map(int, digits)) for digits in WITNESS]
        assert len(group) == 49 and all(good(g) for g in group)
    else:
        group = [g for g in product(range(q), repeat=4) if good(g)]
    matrix = [row(g) for g in group]
    det = 1
    dim = (m+1)**2
    for i in range(dim):
        r = next(j for j in range(i, len(matrix)) if matrix[j][i])
        if r != i:
            det = neg[det]
            matrix[i], matrix[r] = matrix[r], matrix[i]
        pivot = matrix[i][i]
        det = mul(det, pivot)
        for h in range(i+1, len(matrix)):
            a = neg[mul(matrix[h][i], inv[pivot])]
            if a:
                matrix[h] = [add(x, mul(a, y))
                             for x, y in zip(matrix[h], matrix[i])]
                assert matrix[h][i] == 0
    assert det and (q != 7 or det == 4)
    print(f"SL(2,{q}) Sym^{m} has semisimple span rank {dim}.")
    if q == 7:
        print(f"Witness determinant modulo 7 is {det}.")


def stress():
    # Number of three-planes in a 9-dimensional space over the field of 7.
    def falling(top):
        return (7**top-1)*(7**top-7)*(7**top-49)
    index, rem = divmod(falling(9), falling(3))
    assert not rem and not index % 3 and index % 3 == comb(9, 3) % 3
    assert factorial(6)*factorial(3) % 3 == 0
    x, y, q = 1, 2, 7
    assert pow(x-y, 6*3, 3) and (x-y)*(y-x)*(x-q*y)*(y-q*x) % 3
    print(f"The 6+3 flag index at 7 is {index}, divisible by 3.")


if __name__ == "__main__":
    certificate(7, 6)
    certificate(9, 5)
    stress()
