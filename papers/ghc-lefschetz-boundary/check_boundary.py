"""Exact determinant and exceptional pencil checks.

Use only standard library arithmetic. The pencil check is in cohomology,
not a certificate for the analytic positivity thresholds.
"""

from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


def check(valid):
    if not valid:
        raise ArithmeticError("boundary check failed")


def determinant(matrix):
    """Fraction-free elimination over the integers."""
    a = [row[:] for row in matrix]
    n = len(matrix)
    if not n:
        return 1
    sign = previous = 1
    for k in range(n - 1):
        if not a[k][k]:
            i = next((j for j in range(k + 1, n) if a[j][k]), None)
            if i is None:
                return 0
            a[i], a[k] = a[k], a[i]
            sign *= -1
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                value = a[i][j] * a[k][k] - a[i][k] * a[k][j]
                a[i][j], r = divmod(value, previous)
                check(not r)
        previous = a[k][k]
    return sign * a[-1][-1]


def binomial_checks():
    count = 0
    for b in range(13):
        for l in range(b + 1):
            const = (-1)**(l * (l + 1) // 2) * prod(
                F(factorial(b - l) * factorial(j), factorial(b - j)) for j in range(l + 1))
            for t in range(b, b + 7):
                for v in range(6):
                    a = [[comb(t + v + i + j, b) for j in range(l + 1)] for i in range(l + 1)]
                    expected = const * prod(comb(t + v + i, b - l) for i in range(l + 1))
                    check(determinant(a) == expected)
                    count += 1
    return count


def pencil(a, b, q, critical):
    """det((1-t) a + t q b) by exact Newton interpolation."""
    n = len(a)
    check(len(b) == n)
    p = [F(0)] * (n + 1)
    vals = [determinant([[(1 - t) * x + q * t * y for x, y in zip(row, col)]
                         for row, col in zip(a, b)]) for t in range(n + 2)]
    basis = [F(1)]
    for j in range(n + 1):
        for i, r in enumerate(basis):
            p[i] += r * vals[0]
        vals = [y - x for x, y in zip(vals, vals[1:])]
        basis = [(u - j * v) / (j + 1) for u, v in zip([0] + basis, basis + [0])]
    check(vals == [0])
    if critical:
        check(sum(p) == 0)
        p = [sum(p[:j]) for j in range(1, n + 1)]  # divide by 1-t
    check(all(y * p[0] > 0 for y in p))
    return len(p) - 1


def exceptional_checks():
    parent = Path(__file__).resolve().parents[1]
    library = next(parent / d / "check_exceptional.py"
                   for d in ("ghc-exceptional-kernels", "exceptional-kernels")
                   if (parent / d / "check_exceptional.py").is_file())
    funcs = run_path(str(library))
    add, times, xi = (funcs[a] for a in ("add", "times", "xi"))
    z = funcs["Center"](False)
    z.ell = ell = 500
    mul, power, integral = z.mul, z.power, z.integral
    h0 = times(ell, z.H)
    T = add(h0, xi)
    ambient, q = ell**12, 1000
    z.T = xi  # recover the class from its xi-moments
    c = z.moments([times(comb(7, 5), power(h0, 2))] +
                  [times(comb(7, 4 - j) * ell**(3 + j), mul(power(z.H, j), z.gamma))
                   for j in range(3)])
    z.T = T
    for j in range(3):
        check(z.push(mul(xi, power(T, j), c)) ==
              times(comb(7 + j, 4) * ell**(3 + j), mul(power(z.H, j), z.gamma)))
    lift = {(a, k - 1): v for (a, k), v in c.items()}
    check(all(k >= 0 for a, k in lift))
    degrees = {}
    for h in (0, 2, 4):
        basis = z.basis(h - 2, True)
        base = power(z.H, h // 2)
        end = mul(c, power(T, 4 - h))
        start = power(T, 11 - h)
        blocks = []
        for co in (start, end):
            beta = mul(xi, co)
            mat = [[integral(mul(beta, x, y)) for y in basis] for x in basis]
            row = [integral(mul(co, base, x)) for x in basis]
            blocks.append((mat, row))
            if h == 4 and co is end:
                check(all(not integral(mul(beta, x, z.u)) for x in basis))
                check(not integral(mul(co, base, z.u)))
        if basis:
            degrees["E", h - 2] = pencil(blocks[0][0], blocks[1][0], q, h == 4)
        # (ell A-E)^k = ell^k A^k - i_*((T^k-(ell H)^k)/xi)
        delta = add(start, times(-1, power(h0, 11 - h)))
        div = {(a, k - 1): v for (a, k), v in delta.items()}
        check(all(k >= 0 for a, k in div))
        aa0 = ell**(11 - h) - integral(mul(div, base, base))
        aa1 = ambient * ell**(4 - h) - integral(mul(lift, power(T, 4 - h), base, base))
        forms = [[[aa] + row] + [[x] + [-v for v in line] for x, line in zip(row, mat)]
                 for aa, (mat, row) in zip((aa0, aa1), blocks)]
        degrees["Y", h] = pencil(*forms, q, h == 4)
    check(degrees == {("E", 0): 1, ("E", 2): 5, ("Y", 0): 1, ("Y", 2): 2, ("Y", 4): 6})
    return degrees


if __name__ == "__main__":
    print("Binomial determinants checked", binomial_checks())
    print("Degrees after removing critical 1-t", exceptional_checks())
