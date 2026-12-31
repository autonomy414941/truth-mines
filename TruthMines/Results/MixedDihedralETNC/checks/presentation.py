"""Check the signed extension and full-order unit without character tables.

Rational coefficients and integer determinants only. Assertions on.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions are required")

G = tuple(product((0, 1), range(3)))  # (j,i) stands for s^i tau^j


def mul(g, h):
    j, i = g
    k, l = h
    return (j+k) % 2, (i+(-1)**j*l) % 3


def convolution(x, y):
    z = [Q(0)]*6
    for i, g in enumerate(G):
        for j, h in enumerate(G):
            z[G.index(mul(g, h))] += x[i]*y[j]
    return tuple(z)


def scale(c, x):
    return tuple(c*t for t in x)


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def det(rows):
    if not rows:
        return Q(1)
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]) if x)


def matrices(x):
    trivial = sum(x)
    sign = sum(a*(-1)**g[0] for g, a in zip(G, x))
    cols = []
    for i in (0, 1):
        col = [0]*3
        for g, a in zip(G, x):
            # Permutation action on the sum-zero plane.
            col[mul(g, (0, i))[1]] += a
            col[mul(g, (0, 2))[1]] -= a
        assert sum(col) == 0
        cols.append(col[:2])
    return trivial, sign, det(cols)


def unit(x, y):
    assert convolution(x, y) == convolution(y, x) == one
    assert all(u.denominator % 3 for u in x+y)


one = tuple(map(Q, (1, 0, 0, 0, 0, 0)))
tau = tuple(map(Q, (0, 0, 0, 1, 0, 0)))
N = tuple(map(Q, (1, 1, 1, 0, 0, 0)))
D = tuple(map(Q, (0, 1, -1, 0, 0, 0)))
ep = scale(Q(1, 2), add(one, tau))
em = scale(Q(1, 2), add(one, scale(-1, tau)))
assert convolution(D, D) == add(N, scale(-3, one))
assert convolution(tau, D) == scale(-1, convolution(D, tau))


def v3(t):
    assert t
    v = 0
    while t % 3 == 0:
        t //= 3
        v += 1
    return v


def verify(n):
    x = 41**n-1
    assert v3(x) == 1+v3(n)
    for a in ({1, -560} if n == 2 else {-x//3}):
        assert (a+x//3) % (3**v3(x)) == 0
        # Under P+ plus P- = group ring, a G-map is right multiplication.
        split = add(scale(a, convolution(N, ep)),
                    scale(-1, convolution(D, em)),
                    scale(-Q(1, 3), convolution(D, ep)),
                    scale(Q(1, 9*a), convolution(N, em)))
        assert matrices(split) == (3*a, Q(1, 3*a), 1)
        # All 3-minors of the relation on underlying Z_3-lattices.
        cols = []
        for i in range(3):
            rb = [a]*3
            ru = [0]*3
            ru[(i+1) % 3] = -1
            ru[(i-1) % 3] = 1
            cols.append(rb+ru)
        index = gcd(*(int(det(list(t))) for t in combinations(list(zip(*cols)), 3)))
        assert index == abs(3*a) and v3(index) == v3(x)
        # Every allowed change in the two residual evaluations over 3^d.
        t = 3**v3(x)
        for av in range(1, t):
            if av % 3:
                for coeff in range(av % 3, t, 3):
                    r = (x//3)*av*pow(coeff, -1, t)
                    assert (r-x//3) % t == 0 and (2*r-a) % t == 0
    print("weight", n, "torsion", t, "correction", (-x//3) % t)


def verify_lift():
    for c in [Q(1), Q(-1), Q(4, 7), Q(-7, 5)]:
        z = scale(1/c, add(scale(4, one), scale(Q(-13, 10), N)))
        inv = scale(c, add(scale(Q(1, 4), one), scale(Q(13, 4), N)))
        unit(z, inv)
        u = add(scale(Q(1, 10), ep), scale(10, convolution(z, em)))
        v = add(scale(10, ep), scale(Q(1, 10), convolution(inv, em)))
        unit(u, v)
        assert matrices(u) == (Q(1, 10), 1/c, 4/c)
        opposite = (-Q(1, 10)-4)/(3*c)
        assert opposite.denominator % 3 == 0
    print("order unit and inverse, reduced determinants and reversed sign verified")


if __name__ == "__main__":
    for n in (2, 4, 6, 12, 18, 54, 162, 486):
        verify(n)
    verify_lift()
