"""Exact finite checks for the positive-form kernel constructions.

Use the monomial basis of products of projective lines, with no
Lefschetz decomposition in the final rank checks. A nonzero minor
modulo a prime gives the lower bound for rational rank.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def check(valid):
    if not valid:
        raise ArithmeticError("positive kernel check failed")


def matvec(matrix, vector):
    return [sum(a * b for a, b in zip(row, vector)) for row in matrix]


def padding(length, t):
    b = length // 2
    check(length == 2 * b and b >= 2)

    def entry(i, j):
        if i // b == j // b:
            return F(-int(i != j), length - 2)
        return F(1, length) + t * (int(i % b == j % b) - F(1, b))

    rows = range(length)
    matrix = [[entry(i, j) for j in rows] for i in rows]
    signs = [1] * b + [-1] * b
    check(all(sum(row) == 0 for row in matrix))
    check(matvec(matrix, signs) == [-x for x in signs])
    for sign in (1, -1):
        eigenvalue = F(1, length - 2) + sign * t
        for i in range(1, b):
            w = [int(j == i) - int(j == 0) for j in range(b)]
            v = w + [sign * a for a in w]
            check(matvec(matrix, v) == [eigenvalue * a for a in v])
    check(max(abs(x) for row in matrix for x in row) == F(1, length - 2))
    return matrix, signs


def pairs(n):
    # X = (P^1)^2 and u = h_1 - h_2. Here Q(u,u) = -2 and v = 1.
    signs = [1, -1] * n
    matrix = [[F(a * b * int(i // 2 != j // 2), 2 * (n - 1))
               for j, b in enumerate(signs)] for i, a in enumerate(signs)]
    check(matvec(matrix, signs) == signs)
    check(all(sum(row) == 0 for row in matrix))
    return matrix, signs


def lower_rank(matrix, p=65537):
    residues = {x: x.numerator * pow(x.denominator, -1, p) % p
                for row in matrix for x in row}
    a = [[residues[x] for x in row] for row in matrix]
    n = len(a)
    r = 0
    for j in range(n):
        i = next((i for i in range(r, n) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        inv = pow(a[r][j], -1, p)
        pivot = a[r][j:]
        for i in range(r + 1, n):
            if a[i][j]:
                m = a[i][j] * inv % p
                a[i][j:] = [(x - m * y) % p for x, y in zip(a[i][j:], pivot)]
        r += 1
    return r


def full_check(n, lengths):
    blocks = [pairs(n)] + [padding(l, F(i + 1, 997)) for i, l in enumerate(lengths)]
    c = len(blocks)
    d = sum(len(v) for a, v in blocks)
    indices = range(d)
    split = [(b, j) for b, (a, v) in enumerate(blocks) for j in range(len(v))]

    def pieces(subset):
        result = [[] for _ in blocks]
        for i in subset:
            b, j = split[i]
            result[b].append(j)
        return result

    def coefficient(subset):
        groups = pieces(subset)
        if any(len(g) != 2 for g in groups):
            return 1
        return 1 + prod(a[g[0]][g[1]] for (a, v), g in zip(blocks, groups))

    def kernel(subset):
        groups = pieces(subset)
        if any(len(g) != 1 for g in groups):
            return 0
        return prod(v[g[0]] for (a, v), g in zip(blocks, groups))

    # Omega has weight at the monomial complementary to the specified set.
    basis = list(map(frozenset, combinations(indices, c)))
    weights = {frozenset(s): coefficient(s) for s in combinations(indices, 2 * c)}
    check(min(weights.values()) > 0)
    bound = F(1, 2 * (n - 1) * prod(l - 2 for l in lengths))
    check(max(abs(w - 1) for w in weights.values()) == bound)
    for s in map(frozenset, combinations(indices, 2 * c - 1)):
        check(sum(weights[s | {i}] - 1 for i in indices if i not in s) == 0)
    matrix = [[0 if s & t else weights[s | t] for t in basis] for s in basis]
    generator = list(map(kernel, basis))
    check(any(generator))
    check(not any(matvec(matrix, generator)))
    check(lower_rank(matrix) == len(basis) - 1)
    return len(basis)


def main():
    for length in range(4, 33, 2):
        for t in (F(0), F(1, length ** 2), F(-1, length ** 2)):
            a, signs = padding(length, t)
            w = [[int(i != j) - x for j, x in enumerate(row)]
                 for i, row in enumerate(a)]
            check(not any(matvec(w, signs)))
    for p, e, l in product(range(1, 10), range(7), range(4, 44, 2)):
        d, q = p * l + 2 * e, p + e
        check((l - 2) ** p <= comb(d - q, p) - 1)
        if p == q == 1:
            check(l - 2 == comb(d - q, p) - 1)
    cases = [(2, []), (4, []), (8, []), (2, [4]), (4, [4]), (4, [6]),
             (2, [4, 4]), (2, [4, 6])]
    print("Full monomial pairing sizes with corank one:",
          [full_check(n, lengths) for n, lengths in cases])


if __name__ == "__main__":
    main()
