"""Small exact checks for the open-forms estimates. Standard library only."""

from itertools import combinations, product
from math import comb


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def upper(f, value):
    """Largest nonnegative a with f(a) <= value, or -1."""
    lo, hi = -1, 1
    while f(hi) <= value:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if f(mid) <= value:
            lo = mid
        else:
            hi = mid
    return lo


def bounds():
    count = 0
    for d in range(3, 15):
        for n in range(5, 90):
            v, e, sigma = n + 1, d - 1, (n + 1) * (d - 2)
            for b in range(2, (n + 1) // 2):
                gap = sigma - ((n - b) * d - v)
                require(gap == (b + 1) * d - v, (n, d, b))
                for t in range(9):
                    limit = b - n // d - 2 * t - 1
                    for k in {1, 2, max(1, limit), max(1, limit + 1)}:
                        R, B = d * (t + 1), d * (t + k)
                        start = v * e - n - B + 1
                        require(start == sigma + 2 - B, start)
                        require((k <= limit) == (gap >= R + B), (d, n, b, t, k))
                        if k > limit:
                            continue
                        degree = sigma - gap
                        require(degree + R + 1 < start, "second generator shift")
                        require(degree + d < start, "previous truncation")
                        require(degree + R - 1 + n < n * e, "top comparison")
                        count += 1
    for n in range(1, 120):
        for h in range(n + 1):
            for ell in range(h + 1):
                # Six times the lower bound on alpha.
                six_alpha = 3 * (n - h) + 2 * (h - ell)
                k = 1 + (3 * n - six_alpha) // 3
                require(k == 1 + (h + 2 * ell) // 3, (n, h, ell))
                require(3 * (k - 1) <= 3 * n - six_alpha < 3 * k, (k, h))
    print("Shift and spectrum checks passed.", count, "admissible shift tests.")


def examples():
    rows = [(4, 1000, 4003, 97, 305, 874),
            (5, 100, 504, 21, 17, 117),
            (6, 1000, 6005, 39, 588, 919),
            (7, 1000000, 7000006, 240, 713805, 693608),
            (8, 100000, 800007, 87, 74825, 72804),
            (12, 10000, 120011, 26, 8281, 8218)]
    for row in rows:
        d, c = row[:2]
        n = 2 * c + 1
        N = d * (c + 1) - 1
        rho = (n + 1) * (N - n)
        ell = upper(lambda u: comb(u + 2, 3), rho + n + n * n // 4)
        t = upper(lambda u: comb(d + u, d), rho) + 1
        k = 1 + (n + 2 * ell) // 3
        limit = c - n // d - 2 * t - 1
        require((d, c, N, t, limit, k) == row, row)
        print("d, c, N, t, k_max, k_jet", *row)


# A full minor modulo a prime certifies the corresponding lower bound
# in characteristic zero for these integer matrices.
PRIME = 1000003


def reduce_row(row, pivots):
    row = {j: x % PRIME for j, x in row.items() if x % PRIME}
    # Substitute every existing pivot, from left to right.
    for p in sorted(pivots):
        if p not in row:
            continue
        x = row[p]
        for j, y in pivots[p].items():
            z = (row.get(j, 0) - x * y) % PRIME
            if z:
                row[j] = z
            else:
                row.pop(j, None)
    return row


def insert(row, pivots):
    row = reduce_row(row, pivots)
    if row:
        p = min(row)
        u = pow(row[p], -1, PRIME)
        pivots[p] = {j: x * u % PRIME for j, x in row.items()}


def exponents(s):
    return [(i, j) for i in range(s + 1) for j in range(s + 1 - i)]


def jets():
    # Cartesian grid complete intersection of two equations of degree g
    # in P^2. The k-th power has all Taylor coefficients of order < k
    # at every point. The proof predicts interpolation by 2(g-1)+(k-1)g.
    for g in range(2, 5):
        for k in range(1, 5):
            degree = 2 * (g - 1) + (k - 1) * g
            sizes = []
            for s in (degree - 1, degree):
                cols = exponents(s)
                pivots = {}
                for x, y in product(range(g), repeat=2):
                    for a, b in exponents(k - 1):
                        row = {col: comb(i, a) * comb(j, b)
                               * x ** (i - a) * y ** (j - b)
                               for col, (i, j) in enumerate(cols) if i >= a and j >= b}
                        insert(row, pivots)
                sizes.append(len(pivots))
            length = g * g * comb(k + 1, 2)
            require(sizes == [length - k, length], (g, k, sizes, length))
    print("Grid jet interpolation passed for twelve finite schemes.")


def subsets(n, s):
    return [sum(1 << j for j in indices)
            for r in range(min(n, s) + 1) for indices in combinations(range(n), r)]


def sign(a, b):
    return (-1) ** (a & b).bit_count()


def relations(n, s):
    # F = sum(x_i^3/3 + z x_i^2/2), singular only at [1:0:...:0].
    # First quotient by x_i^2 = -z x_i. Use squarefree monomials
    # multiplied by the unique power of z giving total degree s.
    # Remaining relation is z sum x_i, up to a scalar.
    out = {}
    for a in subsets(n, s - 2):
        row = {}
        for j in range(n):
            b = 1 << j
            row[a | b] = row.get(a | b, 0) + sign(a, b)
        insert(row, out)
    # At z=1 multiplication by sum x_i kills only functions
    # supported at the origin of the Boolean grid {0,-1}^n.
    # The origin indicator has squarefree degree n.
    require(len(out) == len(subsets(n, s - 2)) - int(s - 2 >= n), (n, s))
    return out


def joint_rank(n, s):
    # T is the space of cubics vanishing at the node.
    domain = subsets(n, s)
    target = relations(n, s + 3)
    equations = {}
    for b in subsets(n, 3)[1:]:
        block = {}
        for a in domain:
            image = reduce_row({a | b: sign(a, b)}, target)
            for j, coeff in image.items():
                block.setdefault(j, {})[a] = coeff
        for row in block.values():
            insert(row, equations)
    dim = len(domain) - len(relations(n, s))
    return len(equations), dim


def multiplication():
    # Exact shifts reg(S/I)+1=3, reg(S/J^sat)+1=1 for the node.
    # The proof gives injectivity through degree sigma-4 = n-3.
    count = 0
    for n in range(4, 9):
        for s in range(n - 2):
            rank, dim = joint_rank(n, s)
            require(rank == dim, (n, s, rank, dim))
            count += 1
        # Outside the safe range the quotient eventually stabilizes to
        # the node, on which all members of T act by zero.
        require(joint_rank(n, n + 2) == (0, 1), n)
    print("Nodal Jacobian multiplication passed.", count, "injectivity tests.")


if __name__ == '__main__':
    bounds()
    examples()
    jets()
    multiplication()
