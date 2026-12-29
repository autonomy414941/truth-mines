"""Exact arithmetic for section 8 of the complete intersection transfer note.

Run with Python 3.9+ and no third-party packages. A failed check is an
exception even under -O. No random coefficients or modular lifting are used.
"""
from itertools import combinations_with_replacement
from math import comb


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def cubic_matrix():
    """Columns are the products in the cyclic certificate. The three indices are unordered."""
    xs = range(7)
    z = 7
    quadrics = ([[(i, i)] for i in xs]
                + [[(i, z), (i, (i + 1) % 7)] for i in xs]
                + [[(i, (i + shift) % 7) for i in xs] for shift in (2, 3)])
    row = {mon: j for j, mon in enumerate(
        mon for mon in combinations_with_replacement(range(8), 3) if mon[1] != z
    )}
    check(len(row) == len(quadrics) * len(xs) == 112, len(row))
    matrix = [[0] * len(row) for _ in row]
    for col, quad in enumerate(quadrics):
        for j in xs:
            for a, b in quad:
                matrix[row[tuple(sorted((a, b, j)))]][7 * col + j] += 1
    return matrix


def determinant(matrix):
    """Bareiss elimination with row pivoting and checked exact divisions."""
    a = [row[:] for row in matrix]
    n = len(a)
    check(n > 0 and all(len(row) == n for row in a), n)
    last, sign = 1, 1
    for k in range(n - 1):
        i = next((i for i in range(k, n) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            a[i], a[k] = a[k], a[i]
            sign *= -1
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                x = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(x, last)
                check(rem == 0, (i, j, k))
            a[i][k] = 0
        last = pivot
    return sign * a[-1][-1]


def numbers(n, degrees, c):
    d = max(degrees)
    r = len(degrees)
    big_n = n + sum(d - e for e in degrees)
    a = c + r - 1
    t = 1 + (n - sum(degrees)) // d
    check(t == big_n // d - r + 1, (n, degrees, t))
    check(n >= sum(degrees) and 1 <= c <= t, (n, degrees, c, t))
    check(big_n >= a * d and big_n - 1 > 2 * a, (big_n, d, a))
    check(n - r > 2 * c, (n, r, c))
    lhs = a * (big_n - a)
    rhs = comb(d + a, d) - a - 1
    return big_n, a, t, lhs, rhs


def old_deficits(n, p, q, c):
    """All active subsequences for Shimada's (7.1) on (2^p,3^q).

    Positive deficit means the expected-dimension part already fails.
    Sum the restrictions of the projected equations degree by degree.
    """
    for u in range(p + 1):
        for v in range(1, q + 1):
            j = u + v
            lam = c + p + q - j
            degrees = (2,) * u + (2, 3) * v
            required = sum(comb(e + lam - 1, e) for e in degrees)
            available = lam * (n - j - lam + 1)
            yield required - available


def verify():
    det = determinant(cubic_matrix())
    check(abs(det) == 145, det)
    print("112 x 112 absolute determinant", abs(det))
    for p, expected in ((2, [10, 10, 10, 6]), (1, [7, 7, 7, 7, 7])):
        n = 23 - p
        deficits = []
        for q in range(1, 7 - p):
            c = 8 - p - q
            degrees = (2,) * p + (3,) * q
            check(numbers(n, degrees, c) == (23, 7, c, 112, 112), (n, p, q))
            deficits.append(min(old_deficits(n, p, q, c)))
        check(deficits == expected, (n, deficits))
        print("n =", n, "minimum deficits", deficits)
    for a in range(5, 1005):
        num = (a + 1) * (a + 5)
        k = (num + 5) // 6
        n = a - 1 + k
        big_n, step, t, lhs, rhs = numbers(n, (2, 3), a - 1)
        check(big_n == a + k and step == a and lhs >= rhs, a)
        check((t == a - 1) == (a <= 7), (a, t))
        first, second = old_deficits(n, 1, 1, a - 1)
        check(6 * first == a * (num - 6 * (k - 1)) > 0, (a, first))
        check(6 * second == (a - 1) * (a + 1 - 6 * k + num) > 0, (a, second))
    print("1000 checks in the infinite (2,3) series")
    for deg, expected in (((2, 4), (27, 31)), ((5,), (16, 18))):
        result = numbers(10, deg, 2)
        check(result[3:] == expected, result)
        print("n = 10, degrees", deg, "plane inequality fails", expected)


if __name__ == "__main__":
    verify()
