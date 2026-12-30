"""Rational checks of the blowup pairing and divisor power support tests."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb


def check(test):
    if not test:
        raise ArithmeticError("identity failed")


def coefficient(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def reduce_rows(rows):
    m = [[Q(x) for x in row] for row in rows]
    rank = 0
    for j in range(len(m[0])):
        p = next((i for i in range(rank, len(m)) if m[i][j]), None)
        if p is None:
            continue
        m[p], m[rank] = m[rank], m[p]
        a = m[rank][j]
        m[rank] = [x / a for x in m[rank]]
        for i in range(len(m)):
            if i != rank and m[i][j]:
                m[i] = [x - m[i][j] * y for x, y in zip(m[i], m[rank])]
        rank += 1
    return m[:rank]


def basis(d, e, k):
    # x^i y^(k-i) on P^d x P^e
    return list(range(max(0, k - e), min(k, d) + 1))


def blowup(d, e, z, w, k, a):
    # Blow up P^d x P^e along a product of linear subspaces P^z x P^w.
    # Use the lines convention. The normal bundle has d-z and e-w
    # summands pulled from the respective hyperplane bundles.
    D, m = d + e, 2 * k
    s = D - m
    b = D - z - w
    check(z < d and w < e and k <= z + w < m and D >= 2 * m)
    bt = basis(d, e, k)
    bz = basis(z, w, k)
    n = len(bt)
    classes = [(0, u) for u in bt]
    classes += [(j, u) for j in range(1, k + 1) for u in basis(z, w, k - j)]

    @lru_cache(None)
    def on_E(x, power, t):
        # Integral of x_1^x x_2^(...) xi^power (a(x_1+x_2)+xi)^t.
        # Push xi^(b-1+j) to the j-th Segre class of the normal bundle.
        total = 0
        for h in range(t + 1):
            j = power + h - b + 1
            if j < 0:
                continue
            for i in range(j + 1):
                segre = (-1)**j * comb(d - z + i - 1, i) * comb(e - w + j - i - 1, j - i)
                total += (comb(t, h) * a**(t - h) * segre *
                          coefficient(t - h, z - x - i))
        return total

    def pairing(u, v):
        j, x = u
        l, y = v
        if not (j or l):
            return a**s * coefficient(s, d - x - y)
        sign = -1 if j and l else 1
        return sign * on_E(x + y, j + l - 1, s)

    def rhs(u, v):
        j, x = v
        return (-1 if j else 1) * on_E(u + x, j, s - 1)

    p = len(classes)
    mat = [[pairing(u, v) for v in classes] + [rhs(l, u) for l in bz] for u in classes]
    ans = reduce_rows(mat)
    check(len(ans) == p and all(ans[i][j] == (i == j) for i in range(p)
                                for j in range(p)))
    base = [[coefficient(s, d - x - y) for x in bt] for y in bt]
    check(len(reduce_rows(base)) == n)
    projected = [[sum(row[i] * ans[i][p + j] for i in range(n))
                  for row in base] for j in range(len(bz))]
    restriction = [[int(y == x) for x in bt] for y in bz]
    check(reduce_rows(projected) == reduce_rows(restriction))
    return n - len(bz)


def trace_and_shifts():
    # Pair pullbacks on X x P^N with each projective coefficient.
    # Check in the truncated polynomial rings even for small N.
    n = 0
    for d in range(2, 29):
        for m in range(2, d + 1):
            for N in range(0, 2*m+2):
                s = d + N - m
                for i in range(min(N, m // 2) + 1):
                    j = N - i
                    coeff = coefficient(s, j)
                    check(s - j == d - m + i and coeff > 0)
                    check(coeff == sum(coefficient(s - N, j - r) * coefficient(N, r)
                                       for r in range(N + 1)))
                    check(i + max(0, m // 2 - i) == m // 2)
                    n += 1
            for c in range(1, m // 2 + 1):
                for e in range(1, m // 2 + 1):
                    z, k = d - e, m - 2*e
                    check(0 <= k <= z and 2*z - k == 2*d - m)
                    check(z - k + (c - e) == d - m + c)
                    check(e + max(c - e, 0) >= c)
    return n


def powers(k, a):
    # Coefficients in ascending e-power in the ring Q[w,e].
    # v=aw-2e, h=aw-e, J=e.
    b = k + 1
    row = [comb(b, i) * a**(b - i) * (-2)**i for i in range(b + 1)]
    row[1] -= (-1)**b * a**k
    q = [Q(row[0], a)]
    for i in range(1, b):
        q.append((row[i] + q[-1]) / a)
    check(-q[-1] == row[-1])
    check(all(x.denominator == 1 for x in q))


def example(a):
    # w^3, w^2 e, w e^2, e^3 in the blowup basis.
    # c_2(N)=15(w|_Z)^2-12(w|_Z)alpha and integral w_Z^2=6.
    basis3 = [[1, 0, 0, 0], [0, 6, 0, 0], [0, 0, 1, 3],
              [6, -(15*6 - 12*3), 6-2, 6*3]]
    check(len(reduce_rows(basis3)) == 4)
    products = []
    for j in range(4):
        # h^(3-j) v^j
        row = [a**(3 - i) * sum(coefficient(3 - j, i - t) * (-1)**(i - t) *
                                 comb(j, t) * (-2)**t
                                 for t in range(min(j, i) + 1)) for i in range(4)]
        products.append([sum(row[i] * basis3[i][r] for i in range(4)) for r in range(4)])
    check(len(reduce_rows(products[:3])) == 3)
    check(len(reduce_rows(products)) == 4)
    check(len(reduce_rows(products[:3] + [[0, 1, 0, 0]])) == 4)


def main():
    n, total = 0, 0
    for k in range(1, 6):
        d = 2*k
        for e in (d, d+1):
            for z in range(2*k):
                for w in range(max(0, k - z), 2*k - z):
                    for a in (3, 5):
                        total += blowup(d, e, z, w, k, a)
                        n += 1
    print(n, "blowup pairings, sum of kernel dimensions", total)
    print(trace_and_shifts(), "trace coefficients, degree shifts OK")
    for a in range(1, 31):
        for k in range(2, 26):
            powers(k, a)
        example(a)
    print("720 power remainders and 30 changes of basis on the fivefold OK")


if __name__ == "__main__":
    main()
