"""Exact checks for the character and divisor calculations in HigherMoments.md.

No numerical Satake sampling, external data or third-party dependencies.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, factorial, gcd


def fundamental(coefficients, dual=False):
    result = Counter()
    for (a, b), c in coefficients.items():
        if dual:
            a, b = b, a
        for x, y in [(a+1, b), (a-1, b+1), (a, b-1)]:
            if min(x, y) >= 0:
                result[(y, x) if dual else (x, y)] += c
    return result


def dim(a, b):
    return (a + 1)*(b + 1)*(a + b + 2)//2


def hook_sum(j):
    """Schur-Weyl multiplicity by all three-row standard tableau counts."""
    total = 0
    for c in range(j//3+1):
        for b in range(c, (j-c)//2+1):
            a = j-b-c
            numerator = factorial(j)*(a-b+1)*(a-c+2)*(b-c+1)
            denominator = factorial(a+2)*factorial(b+1)*factorial(c)
            assert numerator % denominator == 0
            total += (numerator//denominator)**2
    return total


def first_collision(h, ell):
    for n in range(1, h+ell+1):
        degrees = {a*h+b*(h+ell) for a in range(n+1) for b in range(n+1-a)}
        if len(degrees) != comb(n+2, 2):
            return n
    raise AssertionError


def check():
    for h, ell in combinations_with_replacement(range(1, 27), 2):
        assert first_collision(h, ell) == (h+ell)//gcd(h, ell)
    powers = Counter({(0, 0): 1})
    constants = []
    for j in range(36):
        assert sum(c*dim(*p) for p, c in powers.items()) == 9**j
        constants.append(powers[0, 0])
        assert constants[-1] == hook_sum(j)
        if j >= 3:
            m = 3*j//2-1
            boundary = set()
            for a, b in powers:
                assert (a-b)%3 == 0 and max(2*a+b, a+2*b) <= 3*j
                if max(a, b) > m:
                    boundary.add((max(a, b), min(a, b)))
            assert boundary == {(m+1, j%2)}
            # Evaluate (m,0) times the adjoint via two Pieri steps.
            v = Counter({(m, 0): 1})
            assert fundamental(v) == Counter({(m+1, 0):1, (m-1, 1):1})
            adj = fundamental(fundamental(v), True)
            adj.subtract(v)
            assert adj == Counter({(m+1,1):1, (m-1,2):1, (m,0):1, (m-2,1):1})
            assert sum(c*dim(*p) for p,c in adj.items()) == 8*dim(m,0)
        powers = fundamental(fundamental(powers), True)
    assert constants[:7] == [1, 1, 2, 6, 23, 103, 513]
    for d in range(1, 40):
        for i in range(60):
            assert comb(i+d-1,i)**2 <= comb(i+d*d-1, i)
    print("Verified all hook sums and the degree boundary to j=35, two Pieri formulas, dimension,")
    print("the collision cutoff for h,l <= 26, and sample divisor inequalities.")
    print("c_0 through c_10:", *constants[:11])


if __name__ == "__main__":
    check()
