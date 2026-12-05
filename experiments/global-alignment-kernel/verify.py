"""Exact tests for the alignment criterion and its Gaussian application."""

from fractions import Fraction
from itertools import combinations
from math import comb

Q = Fraction(15, 16)


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def align(x, y, local):
    paths = [[0] * (len(y) + 1) for _ in range(len(x) + 1)]
    paths[0][0] = 1
    for i, a in enumerate(x, 1):
        for j, b in enumerate(y, 1):
            paths[i][j] = local(a, b) * (
                paths[i - 1][j] + paths[i][j - 1] + paths[i - 1][j - 1]
            )
    return paths[-1][-1]


def gram(words, local):
    return [[align(x, y, local) for y in words] for x in words]


def form(matrix, weights):
    return sum(a * b * matrix[i][j]
               for i, a in enumerate(weights) for j, b in enumerate(weights))


def gaussian(x, y):
    return Q ** ((x - y) ** 2)


def corrected(x, y):
    value = gaussian(x, y)
    return value / (2 - value)


def gaussian_witness():
    words = [(i, i + 5) for i in range(4)]
    weights = (1, -3, 3, -1)
    matrix = gram(words, gaussian)
    g = [Q ** (2 * t * t) * (1 + Q ** ((t - 5) ** 2) + Q ** ((t + 5) ** 2)) for t in range(4)]
    for i, row in enumerate(matrix):
        for j, entry in enumerate(row):
            check(entry == g[abs(i - j)], "three-alignment expansion")
    value = form(matrix, weights)
    check(value == 20 * g[0] - 30 * g[1] + 12 * g[2] - 2 * g[3], "quadratic coefficients")
    check(-Fraction(21, 1000) < value < -Fraction(1, 50), "Gaussian witness")
    for i, j in combinations(range(4), 2):
        check(matrix[i][i] * matrix[j][j] > matrix[i][j] ** 2, "two-word control")
    check(form(gram([(i,) for i in range(4)], gaussian), weights) > 0, "one-letter control")
    check(form(gram(words, corrected), weights) > 0, "geometrically divisible control")
    print("Gaussian quadratic form =", value)
    print("The six two-word determinants and both positive controls passed.")


def constant_series(a, b, h):
    """Sum binom(l,a) binom(l,b) h^(l+1) using the Newton expansion."""
    degree = a + b
    differences = [comb(l, a) * comb(l, b) for l in range(degree + 1)]
    value = Fraction(0)
    for j in range(degree + 1):
        # Sum binom(l,j) h^(l+1) as (h/(1-h))^(j+1).
        value += differences[0] * (h / (1 - h)) ** (j + 1)
        differences = [right - left for left, right in zip(differences, differences[1:])]
    return value


def constant_words():
    count = 0
    for k in (Fraction(0), Fraction(1, 7), Fraction(1), Fraction(5, 2)):
        h = k / (1 + k)
        for a in range(5):
            for b in range(5):
                direct = align((0,) * (a + 1), (1,) * (b + 1), lambda x, y: k)
                check(direct == constant_series(a, b, h), "constant-word series")
                count += 1

    # A rank-one positive local kernel can have an indefinite transform.
    letters = (1, 2)
    h = [[Fraction(x * y, 1 + x * y) for y in letters] for x in letters]
    check(form(h, (-4, 3)) == -Fraction(4, 5), "local transform control")
    matrix = gram([(1,), (2,), (1, 1)], lambda x, y: x * y)
    check(form(matrix, (2, -1, 1)) == -1, "mixed-length constant-word obstruction")
    print(f"{count} exact series identities and both rank-one obstruction checks passed.")


if __name__ == "__main__":
    gaussian_witness()
    constant_words()
