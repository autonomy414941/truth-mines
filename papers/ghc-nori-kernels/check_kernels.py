"""Finite checks on chart identities and abstract multidegree rules."""
from fractions import Fraction
from itertools import product
from math import gcd


def need(condition, info):
    if not condition:
        raise ArithmeticError(info)


def splitting():
    checked = 0
    for a, b, x, v in product(range(1, 23), range(1, 23),
                              range(-4, 5), range(-6, 7)):
        left, right = x-b*v, x+a*v
        need(Fraction(a*left+b*right, a+b) == x, (a, b, x, v))
        need(Fraction(right-left, a+b) == v, (a, b, x, v))
        checked += 1
    print("weighted identities", checked)


def charts():
    # xy+zw=0; charts (x,u,w) and (z,v,y) with uv=1 on overlap.
    checks = 0
    for p in (3, 5, 7, 11, 13, 17, 19):
        for x, u, w in product(range(p), repeat=3):
            z, y = x*u % p, -u*w % p
            need((x*y+z*w) % p == 0, "first equation")
            need((z == 0) == (x == 0 or u == 0), "crossing")
            if u:
                v = pow(u, -1, p)
                need((z*v-x) % p == 0 and (-v*y-w) % p == 0, "overlap")
            checks += 1
        for z, v, y in product(range(p), repeat=3):
            x, w = z*v % p, -v*y % p
            need((x*y+z*w) % p == 0, "second equation")
            checks += 1
    print("chart triples", checks)


def semigroup(p, q, scale):
    # Membership in the positive-degree part of the monoid generated
    # by scale*p and scale*q. Beyond the conductor use the gcd rule.
    need(gcd(p, q) == 1 and p >= 2 and q >= 2, "generators")
    bound = scale*(p-1)*(q-1)
    good = set()
    for i in range(0, bound+1, p*scale):
        for j in range(i, bound+1, q*scale):
            good.add(j)

    def test(a):
        return (a in good) if a < bound else (a % scale == 0)

    return test, bound


def grid():
    # Coordinate subspaces of Q^4, encoded by a bit mask. A missing
    # coordinate is a Boolean combination of semigroup memberships,
    # using only one such membership per variable in each formula.
    left, b1 = semigroup(3, 4, 2)
    right, b2 = semigroup(2, 5, 3)
    other, b3 = semigroup(2, 3, 4)
    m, bound = 12, max(b1, b2, b3)

    def space(a, b):
        x, y, z = left(a), right(b), other(b)
        return ((not x) + 2*(not y) + 4*(not (x and y)) + 8*(not (x or z)))

    n = 50
    checks = 0
    for a, b, c in product(range(1, n+1), repeat=3):
        need(not space(a+c, b) & ~(space(a, b) | space(c, b)), (a, b, c))
        need(not space(a, b+c) & ~(space(a, b) | space(a, c)), (b, a, c))
        checks += 2
    masks = {}
    for a, b in product(range(1, 2*n+1), repeat=2):
        key = tuple((x, 0) if x < bound else (0, gcd(x, m)) for x in (a, b))
        need(masks.setdefault(key, space(a, b)) == space(a, b), key)
    for a, b, c in product(range(1, n+1), range(1, n+1), range(bound, 2*n+1)):
        if c % gcd(a, m) == 0:
            need(not space(c, b) & ~space(a, b), ("first", a, b, c))
            need(not space(b, c) & ~space(b, a), ("second", a, b, c))
    need(space(2, 3) != space(2+m, 3+m), "nonperiodic beginning")
    print("grid sums", checks, "mixed gcd boxes", len(masks))


def finite_list():
    # Generate every large number from a list in its own gcd class.
    for m in range(1, 31):
        for low in (1, 8, 31):
            for g in range(1, m+1):
                if m % g:
                    continue
                a = next(i for i in range(low, low+m+1) if gcd(i, m) == g)
                p, q = a//g, (a+m)//g
                need(gcd(p, q) == 1, (p, q))
                for value in range(p*q, p*q+3*m+1):
                    j = value*pow(q, -1, p) % p
                    need(value >= j*q and (value-j*q) % p == 0, value)
    print("finite grid generators for moduli 1..30")


if __name__ == "__main__":
    splitting()
    charts()
    grid()
    finite_list()
