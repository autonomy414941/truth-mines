#!/usr/bin/env python3
"""Exact checks for the wild circuit family. No external dependencies."""
from math import factorial, gcd
from itertools import product


def check(condition):
    if not condition:
        raise ArithmeticError("check failed")


def primes(n):
    return [p for p in range(2, n+1) if all(p % j for j in range(2, int(p**0.5)+1))]


def data(p, a, s):
    q, r = p**a, 2*s
    L = q**r-1
    h = L//(q+1)
    j = (h+r)//(q+1)
    e = a*q*(j+r*h)-q
    beta = [(-q)**(r-1-i) for i in range(r)]
    check(sum(beta) == -h and sum(i*x for i, x in enumerate(beta)) == j)
    check((q+1)*j == h+r and gcd(q, h) == 1 and e >= 2*a)
    return q, r, L, h, j, e


def bad(p, a, s, c, mod=None):
    q, _, L, h, j, e = data(p, a, s)
    x = (pow(L, q*h, mod)*pow(q+1, h, mod)
         - (-1)**(L+q*j)*pow(p, e, mod)*pow(c, L, mod))
    return x if mod is None else x % mod


def det(a, prime):
    a = [list(row) for row in a]
    d = 1
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j] % prime), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            d = -d
        d = d*a[j][j] % prime
        inverse = pow(a[j][j], -1, prime)
        for i in range(j+1, len(a)):
            z = a[i][j]*inverse % prime
            a[i] = [(x-z*y) % prime for x, y in zip(a[i], a[j])]
    return d % prime


def monomials(p, q, r, c):
    # The integral equation before division by p, including the closing edge.
    for i in range(r):
        v = [0]*(r+1)
        v[i] = q
        v[(i+1) % r] = 1
        yield (p if i < r-1 else 1), v
    yield p, [0]*r+[q+1]
    yield p*c, [q]+[0]*(r-1)+[1]


def evaluate(p, q, r, c, point, l, derivatives=()):
    total = 0
    for coeff, powers in monomials(p, q, r, c):
        for i in derivatives:
            coeff *= powers[i]
            powers[i] -= 1
        if coeff:
            for x, d in zip(point, powers):
                coeff = coeff*pow(x, d, l) % l
            total += coeff
    return total % l


def direct_singularities(p, q, r, l):
    """Vary all residues c, solving the original gradient in u0=1.

    The first r-2 partial derivatives determine the subsequent loop entries.
    The last loop derivative is checked directly. No formula for N(c) is used.
    """
    ans = {}
    for t in range(1, l):
        x = [1, t]
        for i in range(1, r-1):
            v = -pow(x[i-1], q, l)*pow(q*pow(x[i], q-1, l), -1, l) % l
            x.append(v)
        if evaluate(p, q, r, 0, x+[1], l, (r-1,)):
            continue
        for z in range(1, l):
            c = -(q+1)*pow(z, q, l) % l
            if not c:
                continue
            point = x+[z]
            if evaluate(p, q, r, c, point, l):
                continue
            check(all(not evaluate(p, q, r, c, point, l, (i,)) for i in range(r+1)))
            mat = [[evaluate(p, q, r, c, point, l, (i, k))
                    for k in range(1, r+1)] for i in range(1, r+1)]
            v = det(mat, l)
            check(v and c not in ans)
            ans[c] = (point, v)
    return ans


def quadratic_trace(s):
    r = 2*s
    points = -1
    for x in product((0, 1), repeat=r+1):
        # x^q = x on F_2, and all coefficients reduce to one.
        value = sum(x[i]*x[(i+1) % r] for i in range(r))+x[-1]+x[0]*x[-1]
        points += int(value % 2 == 0)
    tr = 2**r-1-points
    check(tr == -(2**s))
    return tr


def minkowski():
    # Lower bound pi > 3.14, squared after taking the full integer power.
    # This also checks the b=20 tail bound M(40)>5.
    margins = []
    for b in range(2, 21):
        m = 2*b
        x = 157**m*m**(2*m)
        y = 200**m*factorial(m)**2*5**(m if b == 20 else m-2)
        check(x > y)
        margins.append((10**6*x//y, b))
    print("Minkowski powers min ratio floor ppm", min(margins))
    for p in (3, 5):
        check({pow(2, j, p) for j in range(p-1)} == set(range(1, p)))
    # Stress beyond the range. The displayed Minkowski test alone then fails.
    b, m = 4, 8
    check(22**m*m**(2*m) < 28**m*factorial(m)**2*7**(m-2))


def planes():
    for s in range(2, 10):
        r = 2*s
        for _, exps in monomials(2, 4, r, 1):
            check(any(exps[i] for i in list(range(1, r, 2))+[r]))
    print("plane support tests", 8)


def main():
    minkowski()
    planes()
    print("F2 traces", [quadratic_trace(s) for s in range(2, 9)])
    grid = [(2, 1, 2), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 3, 2),
            (3, 1, 2), (3, 1, 3), (3, 2, 2), (5, 1, 2), (5, 2, 2)]
    total, nodes = 0, 0
    for p, a, s in grid:
        q, r, L, h, j, e = data(p, a, s)
        cnt = 0
        for l in primes(103):
            if l == p:
                continue
            observed = direct_singularities(p, q, r, l)
            expected = {c for c in range(1, l) if not bad(p, a, s, c, l)}
            check(set(observed) == expected)
            if L % l:
                check(bad(p, a, s, 0, l) != 0)
            cnt += len(observed)
            total += l-1
            if (p, a, s) == (2, 2, 2) and l in (7, 29):
                check(1 in observed and bad(p, a, s, 1, l*l))
                print("quintic place, node, integral Hessian", l, *observed[1])
        print("p,a,s,D,j,e,detected nodes", p, a, s, q*h, j, e, cnt)
        nodes += cnt
    print("nonzero coefficient reductions", total, "nodes", nodes)
    n = bad(2, 2, 2, 1)
    check(gcd(n, 2*255) == 1 and n > 1)
    # A genuinely small pair: each singular prime is good on the other.
    for c in range(2, 101):
        if gcd(c, 510) != 1:
            continue
        m = bad(2, 2, 2, c)
        if gcd(m, n) == 1:
            print("quintic pair parameters", 1, c, "decimal lengths", len(str(n)), len(str(m)),
                  "gcd", gcd(m, n))
            break
    else:
        raise ArithmeticError("no pair")
    check(bad(2, 1, 2, 1) == 73*463*4666357909)
    for p, a, s in product((2, 3, 5), range(1, 8), range(2, 18)):
        q, r, L, h, j, e = data(p, a, s)
        if p != 2:
            check(bad(p, a, s, 1, q*q) == (1-q) % (q*q))
        else:
            check((L+q*j) % 2)
        check(bad(p, a, s, 1, p))
    print("large exponent grids", 3*7*16)


if __name__ == "__main__":
    main()
