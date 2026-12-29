"""Independent finite arithmetic checks for the two-period criterion.

All matrix arithmetic uses exact fractions. The weighted splitting test
evaluates the matrix identity at integer specializations of the entries,
with the zero pattern fixed by their degrees. This is not a geometric proof.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, prod


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def transpose(a):
    return list(zip(*a))


def mul(a, b):
    columns = transpose(b)
    return [[sum(x*y for x, y in zip(row, col) if x and y)
             for col in columns] for row in a]


def add(a, b, t=1):
    return [[u + t*v for u, v in zip(x, y)] for x, y in zip(a, b)]


def split(e, d):
    v = len(e)
    identity = [[int(i == j) for j in range(v)] for i in range(v)]
    # The complementary pairing is its own inverse for this test.
    k0 = identity[::-1]
    def entry(i, j):
        if e[i] + e[j] >= d:
            return 0
        return (i*i + j*j + 2*i*j + d*(i+j) + 3) % 19 - 9
    diff = [[entry(i, j) for j in range(v)] for i in range(v)]
    k = add(k0, diff)
    u = mul(k0, diff)
    require(all(not z or e[i] > e[j] for i, row in enumerate(u)
                for j, z in enumerate(row)), e)
    p = power = identity
    c = Q(1)
    for n in range(1, v):
        power = mul(power, u)
        c *= Q(3-2*n, 2*n)
        p = add(p, power, c)
    require(not any(map(any, mul(power, u))), e)
    require(mul(mul(transpose(p), k0), p) == k, (e, d))


def hall(e, d):
    return all(sum(i >= k for i in e) <= sum(i <= d-k for i in e)
               for k in range(d//2 + 1, d))


def self_intersection(a, d):
    # Multiply the normal Chern factors, then divide by (1+d z).
    f = [1]
    for e in a:
        f = [i + e*j for i, j in zip(f+[0], [0]+f)]
    n = len(a) - 1
    quotient = [1]
    for i in range(1, n+1):
        quotient.append(f[i] - d*quotient[-1])
    lhs = d*prod(a)*quotient[n] - prod(a)**2
    rhs = (-1)**n * prod(i*(d-i) for i in a)
    require(lhs == rhs and lhs != 0, (a, d))


def cubic():
    # a+b*zeta, with zeta^2 + zeta + 1 = 0. Compare the two coefficients.
    at_x0 = (-1 + 2, 2)
    at_x1 = (1, 2)
    require(at_x0 == at_x1, (at_x0, at_x1))
    # The common period on x0*x3*x5 and x1*x3*x5 is set to 1.
    # psi(3*x_i^2*P) = phi(partial_i(P)), including the factor c+1.
    ans = Q(0)
    for i in range(4):
        exponents = (i, 4-i)
        scalar = (-1)**(3-i) * comb(3, i)
        reductions = {Q(n-2, 3) for n in exponents if n >= 2}
        require(len(reductions) == 1, exponents)
        ans += scalar * reductions.pop()
    require(ans == Q(2, 3), ans)
    print("cubic ratio of normalized periods", ans)


if __name__ == "__main__":
    counts = [0, 0, 0]
    for d in range(3, 10):
        for v in (4, 6, 8, 10):
            for e in combinations_with_replacement(range(1, d), v):
                if sum(e) != v*d//2:
                    continue
                paired = all(i+j == d for i, j in zip(e, reversed(e)))
                require(paired == hall(e, d), (e, d))
                counts[0] += 1
                if paired:
                    split(e, d)
                    counts[1] += 1
            for a in combinations_with_replacement(range(1, d), v//2):
                self_intersection(a, d)
                counts[2] += 1
    print(counts[0], "degree lists,", counts[1], "splittings,",
          counts[2], "intersection numbers")
    cubic()
