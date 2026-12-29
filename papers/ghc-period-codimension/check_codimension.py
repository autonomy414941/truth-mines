"""Exact checks for Geometric coniveau on large components of period loci.

The product tests enumerate leading monomial sets. The last tests use the
actual Hilbert function of a complete intersection of paired degrees.
None of these computations certifies a geometric assertion.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, prod


def require(ok, example):
    if not ok:
        raise ArithmeticError(example)


@lru_cache(None)
def powers(v, d):
    if v == 1:
        return ((d,),)
    return tuple((x,) + other for x in range(d + 1)
                 for other in powers(v - 1, d - x))


def counts(v, n):
    return comb(n + v - 1, v - 1) if n >= 0 else 0


def check_blocks():
    trials = 0
    for v, d in product(range(2, 6), range(8)):
        mons = powers(v, d)
        require(len(mons) == counts(v, d), (v, d))
        for e in range(d + 1):
            block = powers(v, e)
            for b in block:
                num = sum(prod(comb(x, y) for x, y in zip(a, b))
                          for a in mons)
                require(num * len(block) == len(mons) * comb(d, e), (v, d, b))
                trials += 1
    return trials


def subsets(values):
    for mask in range(2 ** len(values)):
        yield [x for i, x in enumerate(values) if mask >> i & 1]


def check_products():
    trials = 0
    for v, dmax in [(2, 8), (3, 4), (4, 2)]:
        for e, f in combinations_with_replacement(range(1, dmax + 1), 2):
            if e + f > dmax:
                continue
            left, right = powers(v, e), powers(v, f)
            total = len(powers(v, e + f))
            for u, w in product(subsets(left), subsets(right)):
                covered = {tuple(a + b for a, b in zip(x, y))
                           for x in u for y in w}
                # The two-block version implies the full product inequality.
                require((total - len(covered))*len(left)*len(right) <=
                        total*((len(left)-len(u))*len(right) +
                               (len(right)-len(w))*len(left)), (u, w))
                trials += 1
    return trials


def check_recursion():
    trials = 0
    for m in range(2, 18):
        v = m + 2
        for d in [2*v, 2*v+1, 4*v, 16*v-1, 64*v]:
            for c in range(1, m//2 + 1):
                n = (c + 1)*d - v
                for a in {1, 2, d//4, d//2, (d-1)//2}:
                    last = ((v - c)*d - v)//(d-a)
                    s = lambda k: counts(v, k)
                    require(1 <= last <= 2*(v - c), (m, d, c, a))
                    top = v*(d-2)
                    require(n-d + last*(d-a) <= top <
                            n-d + (last+1)*(d-a), (m, d, c, a))
                    coeff = Fraction(s(n-a), s(d))
                    expanded = [coeff]
                    require(n-a >= d, (m, d, c, a))
                    for j in range(1, last):
                        deg = n + j*d - a
                        require(deg >= d + 2*a, (m, d, c, a, j))
                        coeff = s(deg)*(Fraction(1, s(d)) + 2*coeff/s(a))
                        expanded = [Fraction(s(deg), s(d))] + [
                            2*x*s(deg)/s(a) for x in expanded]
                    require(sum(expanded) == coeff, (m, d, c, a))
                    trials += 1
    return trials


def paired_coefficient(v, d, degrees):
    # Hilbert series at d from a sparse signed numerator.
    terms = {0: 1}
    for e in degrees:
        for shift in [e, d-e]:
            for n, val in list(terms.items()):
                if n + shift <= d:
                    terms[n+shift] = terms.get(n+shift, 0) - val
    return sum(coef * counts(v, d-n) for n, coef in terms.items())


def check_degrees():
    trials = 0
    for c in range(1, 8):
        r, v = c+1, 2*c+2
        for degrees in combinations_with_replacement(range(1, 6), r):
            D = prod(degrees)
            u = r*(D-1)
            threshold = 4*(r+1)*D+2*v
            for d in [threshold, threshold+1, 5*threshold]:
                require((r+1)*(2*D-1) + c*(d-2) < r*(d-2), (degrees, d))
                require(u+D < d-1 and u+1+c == r*D, (degrees, d))
                lower = D*comb(d-D+c+1, c) - r*D*comb(u+1+c, c)
                require(paired_coefficient(v, d, degrees) >= lower > 0,
                        (degrees, d))
                trials += 1
    return trials


if __name__ == "__main__":
    print(check_blocks(), "uniform marginals,", check_products(),
          "product inequalities,", check_recursion(), "rank recursions,",
          check_degrees(), "paired Hilbert coefficients")
