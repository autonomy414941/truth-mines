"""Arithmetic checks for a common-radical criterion. Standard library only."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd, prod


def check(ok):
    if not ok:
        raise ArithmeticError("consistency check failed")


def det(rows):
    # Fraction-free elimination over Z.
    a = [r[:] for r in rows]
    old, sign = 1, 1
    n = len(a)
    for j in range(n - 1):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            return 0
        if p != j:
            a[j], a[p] = a[p], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, n):
            for r in range(j + 1, n):
                v = pivot * a[i][r] - a[i][j] * a[j][r]
                a[i][r], rem = divmod(v, old)
                check(rem == 0)
        old = pivot
    return sign * a[-1][-1]


def exceptional(k, t):
    return [[-int(i+j >= k+1) - t*int(i+j >= k) for i in range(1, k+1)]
            for j in range(1, k+1)]


def binom(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def blocks():
    n = 0
    for m in range(23):
        for r in range(m+1):
            for l in range(1, 16):
                a = [[binom(m, r+i-j) for j in range(l)] for i in range(l)]
                d = det(a)
                check(d > 0)
                check(d * prod(comb(r+i, r) for i in range(l))
                      == prod(comb(m+i, r) for i in range(l)))
                n += 1
    print(n, "positive Toeplitz determinants")


def maximal():
    n = 0
    for m in range(8):
        for l in range(1, 8):
            rows = [[binom(m, i-j) for j in range(l)] for i in range(m+l)]
            for ii in combinations(range(m+l), l):
                check(det([rows[i] for i in ii]) > 0)
                n += 1
    print(n, "invertible convolution submatrices")


def value(k, t):
    return F(t)**(k+1)/(1+t)


def represent(k, q):
    t0 = F(-2)
    x = value(k, t0)
    a = max(0, int(q//x + 1))
    r = q-a*x
    b = max(2, r.denominator)
    n = abs(r)*b**k*(b-1)
    check(n.denominator == 1)
    return [(a, t0), (n.numerator, F(-1, b))]


def rational():
    n = 0
    for k in range(2, 19):
        for j in range(-20, 21):
            if not j:
                continue
            for d in range(1, 9):
                q = F(j, d)
                terms = represent(k, q)
                check(all(isinstance(c, int) and c >= 0 and t < 0 and t != -1
                          for c, t in terms))
                check(sum(c*value(k, t) for c, t in terms) == q)
                n += 1
    print(n, "rational representations (stored with multiplicities)")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def exceptional_test():
    n = 0
    for k in range(2, 16):
        for t in [-3, -2, -1, 1, 2, 3]:
            m = exceptional(k, t)
            if t == -1:
                check(all(v == int(i+j == k-2)
                          for i, row in enumerate(m) for j, v in enumerate(row)))
            else:
                col = [-(-t)**j for j in range(k-1)] + [F((-1)**k*t**(k-1), 1+t)]
                check([dot(row, col) for row in m] == [0]*(k-1)+[1])
            for p in range(1, k):
                l = k-p
                block = []
                for i in range(1, l+1):
                    row = []
                    for j in range(1, l+1):
                        # Coefficients of the integral before scaling. The
                        # surviving power in the scaled limit is k-i-j.
                        term = [binom(2*p, b) * (-int(i+j+b-1 >= k)
                                                  -t*int(i+j+b >= k))
                                for b in range(2*p+1)]
                        check(all(not v or i+j+b >= k for b, v in enumerate(term)))
                        v = sum(x for b, x in enumerate(term) if i+j+b == k)
                        check(v == -t*binom(2*p, k-i-j))
                        row.append(v)
                    block.append(row)
                check(det(block) != 0)
                n += 1
    print(n, "lower exceptional limits")


def bundle_test():
    n = 0
    for m in range(1, 12):
        for q in range(12):
            for a in range(m+1):
                # One primitive string on the base. Compute the lowest
                # power after pushforward for a split model bundle.
                block = []
                for i in range(a+1):
                    row = []
                    for j in range(a+1):
                        terms = [(b+i+j-m, comb(m+q, b)*3**(b+i+j-m))
                                 for b in range(m+q+1) if b+i+j >= m]
                        v = sum(x for e, x in terms if e == 0)
                        check(v == binom(m+q, m-i-j))
                        row.append(v)
                    block.append(row)
                check(det(block) != 0)
                n += 1
    print(n, "limiting projective bundle blocks")


def fivefold():
    old = [[4, 0, -6, 0], [0, -6, -6, -1], [-6, -6, 30, 0], [0, -1, 0, 0]]
    h = [[0]*12 for _ in range(12)]
    for i, row in enumerate(old):
        h[i][:4] = [2*x for x in row]
    for j in range(4):
        off = 4+2*j
        for i, row in enumerate(exceptional(2, F(-3, 2))):
            check(all((2*x).denominator == 1 for x in row))
            h[off+i][off:off+2] = [int(2*x) for x in row]
        h[2][off+1] = h[off+1][2] = -3
    r = [3, -2, 2, 0]+[-3, 9]*4
    check(gcd(*r) == 1)
    check(det(h) == 6144)
    check([dot(row, r) for row in h] == [0, 0, 0, 4]+[0]*8)
    sub = [[v for j, v in enumerate(row) if j != 3] for i, row in enumerate(h)
           if i != 3]
    check(det(sub) == 0)
    check(det([row[:-1] for row in sub[:-1]]) != 0)
    print("Fivefold determinant 6144 and divisor-product corank one")


if __name__ == "__main__":
    blocks()
    maximal()
    rational()
    exceptional_test()
    bundle_test()
    fivefold()
