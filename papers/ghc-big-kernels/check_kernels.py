"""Exact arithmetic examples for big divisor kernels. Standard library only.

The formal first-blowup forms allow an arbitrary symmetric base and a
one-dimensional numerical ring in each degree of the center. We do not
infer geometric realizability from those data. The final fivefold is a
specific iterated blowup of projective space.
"""

from fractions import Fraction as F
from math import comb


def check(b):
    if not b:
        raise ArithmeticError("failed identity")


def dot(x, y):
    check(len(x) == len(y))
    return sum(a*b for a, b in zip(x, y))


def act(a, x):
    return [dot(r, x) for r in a]


def form(a, x, y):
    return dot(x, act(a, y))


def det(a):
    b = [[F(x) for x in row] for row in a]
    n = len(b)
    d = F(1)
    for i in range(n):
        j = next((r for r in range(i, n) if b[r][i]), None)
        if j is None:
            return F(0)
        if j != i:
            b[i], b[j] = b[j], b[i]
            d = -d
        d *= b[i][i]
        for r in range(i+1, n):
            c = b[r][i] / b[i][i]
            if c:
                for j in range(i, n):
                    b[r][j] -= c * b[i][j]
    return d


def first(b, a, w, c):
    """Build the pairing by integration, then check polynomial division."""
    k = len(c)-1
    v, n = act(a, w), len(w)
    tau = dot(v, w)
    sigma = sum(c[i]*(-b)**(k-i) for i in range(k+1))
    if b*sigma == tau:
        return None
    beta = F(b, b*sigma-tau)
    segre = {0: 1}
    for t in range(1, k+1):
        segre[t] = -sum(c[i]*segre[t-i] for i in range(1, t+1))
    q = [[b*u for u in row]+[0]*(k-1)+[v[i]] for i, row in enumerate(a)]
    for i in range(1, k+1):
        q.append((v if i == k else [0]*n) +
                 [-b*segre.get(i+j-1-k, 0)-segre.get(i+j-k, 0)
                  for j in range(1, k+1)])
    poly = [1]
    for ci in c[1:]:
        poly.append(ci-b*poly[-1])
    check(poly[-1] == sigma)
    z = [beta*r/b for r in w]+[-beta*r for r in poly[-2::-1]]
    lam = [0]*(n+k-1)+[-1]
    check(act(q, z) == lam)
    check(dot(lam, z) == beta and form(q, z, z) == beta)
    check(det(q))
    return q, z, lam


def test_first():
    base = [[3, 1, 0], [1, -2, 2], [0, 2, 1]]
    check(det(base))
    count = 0
    for k in range(2, 11):
        for b in (2, 3, 8, 19):
            for w in ([1, 0, 0], [0, 1, 0], [F(3, 4), F(2, 3), -1]):
                for c in ([comb(k+1, i) for i in range(k+1)],
                          [1]+[0]*k, [1, -1]+[0]*(k-1),
                          [(-1)**j*(j+1) for j in range(k+1)]):
                    if first(b, base, w, c) is not None:
                        count += 1
    print(count, "first-blowup forms")


def value(k, x):
    return x**(k+1)/(x-1)


def derivative(k, x):
    return x**k*(k*x-k-1)/(x-1)**2


def test_sum():
    n = 0
    for k in range(2, 25):
        for y in (F(i, 10*k) for i in range(1, 10)):
            check(value(k, 1-y)+value(k, 1+y) ==
                  2*sum(comb(k+1, 2*j+1)*y**(2*j) for j in range(1+k//2)))
            check(derivative(k, 1-y) < 0 and derivative(k, 1+y) < 0)
            n += 1
    print(n, "symmetric pairs")
    # Cubature example on S^4 for all degrees through three before
    # multiplying by 1+u_1. The ten nodes are the signed axes.
    cases = 0
    for k in (2, 3):
        for c in (F(1, 11), F(1, 17)):
            poly = lambda t: value(k, 1-t)+value(k, 1+t)
            a = 10*poly(c)+2*comb(k+1, 3)*2*(c/2)**2
            b = 4*comb(k+1, 3)*c*c
            for j in range(1, 18):
                slopes = [j, -j+1, 2, 3]
                den = sum(t*t for t in slopes)+1
                v = [F(2-den, den)]+[F(2*t, den) for t in slopes]
                check(dot(v, v) == 1)
                args = [c+sign*c*x/2
                        for i, x in enumerate(v) for sign in (-1, 1)
                        for _ in range(1+sign*int(i == 0))]
                check(len(args) == 10 and min(args) > 0 and max(args) < F(1, k))
                check(sum(poly(t) for t in args) == a+b*v[0])
                cases += 1
    print(cases, "weighted sphere evaluations")


def second(k, q, lam, xs):
    """Assemble the whole matrix. No inverse formula is used here."""
    n, m = len(lam), len(lam)+k*len(xs)
    rows = [row[:]+[0]*(m-n) for row in q]+[[0]*m for _ in range(m-n)]
    for index, x in enumerate(xs):
        off = n+index*k
        for i, ell in enumerate(lam):
            rows[i][off+k-1] = rows[off+k-1][i] = -x*ell
        for j in range(1, k+1):
            for l in range(1, k+1):
                rows[off+j-1][off+l-1] = x*int(j+l >= k)-int(j+l >= k+1)
    return rows


def test_second(k, q, z, lam, xs):
    beta = dot(z, lam)
    check(beta*sum(value(k, x) for x in xs) == 1)
    check(all(0 < abs(x-1) < F(1, k) for x in xs))
    r = z[:]
    for x in xs:
        r.extend([-beta*x**i for i in range(1, k)]+[beta*x**k/(x-1)])
    matrix = second(k, q, lam, xs)
    check(not any(act(matrix, r)))
    # Nonzero principal cofactor proves corank exactly one.
    pivot = next(i for i, a in enumerate(r) if a)
    check(det([row[:pivot]+row[pivot+1:]
               for i, row in enumerate(matrix) if i != pivot]))
    base = second(k, q, lam, [F(0)]*len(xs))
    check(form(base, r, r) < 0)
    for i, x in enumerate(xs):
        ys = xs[:]
        ys[i] += 1
        shift = second(k, q, lam, ys)
        check(form(shift, r, r) == -beta**2*derivative(k, x) > 0)
    return r


def test_matrices():
    cases = 0
    for k in range(2, 9):
        for t in range(2, 7):
            xs = [1+F(1, k*t), 1-F(1, k*t), 1-F(1, k*(t+3))]
            s = sum(value(k, x) for x in xs)
            check(s)
            beta = 1/s
            # Both signs of the inverse norm are allowed.
            for q, z, lam in [([[s]], [beta], [1]),
                              ([[2-s, s-1], [s-1, -s]], [1, 1-beta], [beta, 0])]:
                check(act(q, z) == lam and dot(z, lam) == beta)
                test_second(k, q, z, lam, xs)
                cases += 1
    print(cases, "second-blowup matrices with simple kernel")


def fivefold():
    q, z, lam = first(2, [[1]], [1], [1, 3, 3])
    check(q == [[2, 0, 1], [0, -1, 1], [1, 1, 0]])
    check(z == [1, -2, -2] and lam == [0, 0, -1])
    xs = [F(i, 17) for i in (10, 15, 24)]
    r = test_second(2, q, z, lam, xs)
    check(sum(value(2, x) for x in xs) == F(1, 2))
    check(r[0] == 1 and len(r) == 9)
    print("fivefold kernel", " ".join(map(str, r)))


if __name__ == "__main__":
    test_first()
    test_sum()
    test_matrices()
    fivefold()
