"""Finite exact checks for Log-free zero density for cuspidal twists.

Uses only integer/rational arithmetic. It does not test continuation or
zero locations. Every case below must pass with no floating tolerance.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import prod


def det(m):
    # Fraction-free row elimination with exact divisions.
    a = [list(row) for row in m]
    sign, prev = 1, 1
    for i in range(len(a) - 1):
        if not a[i][i]:
            j = next((k for k in range(i + 1, len(a)) if a[k][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign *= -1
        p = a[i][i]
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                v = p*a[j][k] - a[j][i]*a[i][k]
                assert v % prev == 0
                a[j][k] = v // prev
        prev = p
    return sign*a[-1][-1]


def schur(alpha, lam):
    if len(lam) > len(alpha):
        return 0
    n = len(alpha)
    f = lam + (0,)*(n-len(lam))
    value = det([[y ** (n-j-1+k) for j, k in enumerate(f)] for y in alpha])
    den = prod(a-b for a, b in combinations(alpha, 2))
    assert den and value % den == 0
    return value // den


def partitions(k, cap):
    if not k:
        yield ()
    for x in range(min(cap, k), 0, -1):
        for tail in partitions(k-x, x):
            yield (x,) + tail


def e(alpha, j):
    return sum(prod(t) for t in combinations(alpha, j))


def h(alpha, j):
    return sum(prod(t) for t in combinations_with_replacement(alpha, j))


def geometric_product(alpha, limit):
    f = [1] + [0]*limit
    for a in alpha:
        for i in range(1, limit+1):
            f[i] += a*f[i-1]
    return f


def hook_tests():
    count = 0
    for alpha in [(3,), (1,-1), (2,3), (-3,2,1), (1,0,-2,4),
                  (2,-1,-3,4,0), (2,-5,3,4,1,0), (2,-5,3,4,1,0,6)]:
        n = len(alpha)
        rs = geometric_product([a*b for a in alpha for b in alpha], 13)
        for k in range(1, 14):
            coeff = [(-1)**j * e(alpha, j) * h(alpha, k-j) for j in range(k+1)]
            hooks = [(-1)**j * schur(alpha, (k-j,)+(1,)*j) for j in range(k)]
            assert coeff == [a-b for a,b in zip(hooks+[0], [0]+hooks)]
            assert sum(coeff) == 0
            assert rs[k] == sum(schur(alpha, l)**2 for l in partitions(k, k))
            assert sum(z*z for z in hooks) <= rs[k]
            assert coeff[0]**2 <= rs[k] and coeff[k]**2 <= rs[k]
            count += 1
    return count


def ratio_tests():
    # Multiply each local weighted series by the Euler denominator.
    count = 0
    for a in [Q(-1), Q(0), Q(1), Q(3, 7)]:
        for f in [Q(0), Q(1, 2), Q(9, 10), Q(1)]:
            coeff = [Q(1)] + [(1-f)*a**i for i in range(1,40)]
            assert [u-a*v for u,v in zip(coeff,[0]+coeff)] == [1,-a*f]+[0]*38
            # Omitting a prime can only decrease the principal residue.
            for p in (2, 3, 7, 13, 10007):
                assert 0 < (1-Q(1,p))/(1-f/p) <= 1
            count += 1
    return count


def exponent_tests():
    count = 0
    for n in list(range(1,35))+[100,10000,10**6]:
        for eps in [Q(1), Q(1,10), Q(1,1000), Q(1,10**10)]:
            eta = eps/8
            a = eta/32
            b = Q(n,2)+eta
            xi = eta/(16*(n+1))
            delta = a/(64*b)
            assert 2*b*delta < a/16 and delta < Q(1,8)
            direct = n*(Q(1,2)+xi)+3*a*(1+2*xi)-(1-delta+xi)*(b-a)
            assert direct < -eta/2
            for sigma0 in [Q(3,4)+Q(1,10**9), Q(19,25), Q(9,10), Q(1)]:
                kappa = min(Q(1,200),(sigma0-Q(3,4))/20)
                ell = kappa/1000
                assert 2*ell-kappa*(Q(1,8)-ell) < 0
                assert 2*sigma0-2*kappa-Q(3,2)>0
                assert Q(3,8)-1+sigma0-kappa>0
                assert 4*ell+Q(n,2)*(1-sigma0-Q(3,8)) < 0
                assert 2*ell-Q(n,2)*kappa < 0
                count += 1
    return count


if __name__ == "__main__":
    print("hook and Cauchy identities:", hook_tests())
    print("local ratios:", ratio_tests())
    print("edge and dyadic exponents:", exponent_tests())

