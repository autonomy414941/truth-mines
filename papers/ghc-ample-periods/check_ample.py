"""Exact finite checks for High degree ample divisors.

Only the integer estimates and linear algebra are tested. There is no
geometric or conjectural input in these checks. Standard library only.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, prod


def require(condition, case):
    if not condition:
        raise ArithmeticError(case)


def pole_tests():
    count = 0
    for m in range(2, 17):
        p = m + 1
        last = 4*(p+1)
        for c, u, s in product(range(1, m//2+1), (1, 4, 9), (1, 3, 7)):
            for d in (8*(u+s), 8*(u+s)+1, 12*(u+s)+3):
                dp = d-u
                size = (c+1)*d - 2*u
                for a in range(1, d//2+1):
                    case = (m, c, u, s, d, a)
                    require(size >= max(dp+a, 3*a), case)
                    require(size-dp == c*d-u, case)
                    for k in range(1, last+1):
                        word = size + (k-1)*dp
                        require(word-k*a == k*(d-a-u)+c*d-u > 0, case)
                        if k > 1:
                            require(word-a >= dp+2*a, case)
                    # Affine lower bound in k. Test its value and slope.
                    const = (c-p-1)*dp - (p+1)*s
                    require(dp-a > 0 and const+last*(dp-a) > 0, case)
                    count += 1
    return count


def koszul_tests():
    count = 0
    for c, delta, s, v in product(range(1, 12), range(1, 14), (1, 4), (1, 3)):
        r = c+1
        u = r*(delta+s)
        # vH+B is fixed ample. H-coefficients after writing D as
        # (d-v)H+(vH+B) are used to test positivity.
        d = 1+v+2*(r+1)*delta+r*s
        require(d-v-(r+1)*2*delta-c*s > 0, (c, delta, s, v))
        require(u+delta < d-v+s, (u, delta, d))
        require(u+delta-r*delta == r*s+delta, (c, delta, s))
        for (k, b), low, high in product(((r, 0), (r, delta), (c, 0)),
                                         range(r+1), range(r+1)):
            e = k-high
            h = b+low*delta+high*s
            case = (c, delta, s, v, k, b, low, high)
            require(0 <= h <= (r+1)*delta+r*s, case)
            require(e*(d-v) > h if e > 0 else
                    h >= s if e == 0 else -e*d+h >= d, case)
            count += 1
        # Telescoping Hilbert function of the projected hypersurface.
        a = d-v
        gap = comb(a+c+1, c+1)-comb(a-delta+c+1, c+1)
        require(gap >= delta*comb(a-delta+c+1, c), (a, c, delta))
        require(gap == sum(comb(a-i+c, c) for i in range(delta)), (a, c, delta))
    return count


def padding_tests():
    count = 0
    for dim in range(1, 37):
        for j in range((dim+1)//2):
            s = dim-2*j
            require(dim+s-1 == 2*(dim-j)-1, (dim, j))
            # A monomial L^a u in degree dim+s with primitive string
            # length w+1. Coefficients of the adjacent inverse solve
            # L beta[0] = alpha, L beta[e] = -beta[e-1].
            for w in range(s, dim+1, 2):
                a = (w+s)//2
                coeff = Fraction(2*w+1, a+1)
                for e in range(s):
                    exponent = a-e-1
                    require(0 <= exponent < w, (dim, j, w, e))
                    require(dim-w+2*exponent+2*e == dim+s-2, (dim, j, w, e))
                    value = coeff if e == 0 else -previous
                    previous = value
                require(exponent+s == a and value == (-1)**(s-1)*coeff, (dim, j, w))
                count += 1
    return count


def raise_one(x):
    w, u, a = x
    if a < w:
        yield (w, u, a+1), 1


def lower_one(x):
    w, u, a = x
    if a:
        yield (w, u, a-1), a*(w-a+1)


def tensor(op, xy):
    x, y = xy
    for z, coefficient in op(x):
        yield (z, y), coefficient
    for z, coefficient in op(y):
        yield (x, z), coefficient


def adjoint_tests(dim):
    # Two copies per string. Include alternating primitive pairings
    # for every odd degree, so the diagonal is not naively symmetric.
    basis = [(w, u, a) for w in range(dim+1)
             for u in range(2) for a in range(w+1)]

    def dual(x):
        w, u, a = x
        return w, 1-u, w-a

    def pair(x):
        w, u, _ = x
        return (-1)**((dim-w)*u)  # integral of x times dual(x)

    def apply(correspondence, z):
        ans = defaultdict(int)
        for (x, y), value in correspondence.items():
            if x == dual(z):
                ans[y] += pair(z)*value
        return {k: v for k, v in ans.items() if v}

    diagonal = {(x, dual(x)): pair(dual(x)) for x in basis}
    lowering = defaultdict(int)
    for xy, value in diagonal.items():
        for yz, factor in tensor(lower_one, xy):
            lowering[yz] += value*factor
    for x in basis:
        require(apply(diagonal, x) == {x: 1}, (dim, x))
        require(apply(lowering, x) == {y: 2*b for y, b in lower_one(x)}, (dim, x))

    count = 0
    for x, y in product(basis, repeat=2):
        xy = (x, y)
        comm = defaultdict(int)
        for first, second, sign in [(raise_one, lower_one, 1), (lower_one, raise_one, -1)]:
            for mid, b in tensor(first, xy):
                for target, a in tensor(second, mid):
                    comm[target] += sign*a*b
        comm[xy] -= x[0]+y[0]-2*x[2]-2*y[2]
        require(not any(comm.values()), (dim, x, y))
        count += 1
    return count


def inverse_tests():
    count = 0
    for dim in range(21):
        for s in range(dim+1):
            eigen = []
            for w in range(s, dim+1, 2):
                a = (w+s)//2
                e = prod((a-i)*(w-a+i+1) for i in range(s))
                require(e > 0 and w-2*(a-s) == s, (dim, s, w))
                eigen.append(e)
            # Q(X) = (1 - product (1-X/e)) / X.
            poly = [Fraction(1)]
            for e in set(eigen):
                poly = [v-u/e for u, v in zip([Fraction(0)]+poly, poly+[Fraction(0)])]
            require(poly[0] == 1, (dim, s))
            for e in eigen:
                q = -sum(x*e**i for i, x in enumerate(poly[1:]))
                require(e*q == 1, (dim, s, e))
                count += 1
    return count


if __name__ == "__main__":
    totals = [pole_tests(), koszul_tests(), padding_tests(),
              sum(adjoint_tests(i) for i in range(12)), inverse_tests()]
    print("pole, Koszul, padding, tensor and inverse cases", totals)
    print("All checks passed", sum(totals))
