"""Finite checks for the sharp contact inequality and normal selection.

The excised future cone is an extendible development. The positive-gap
calculation uses two ordinary receivers, not an example in a maximal spacetime.
"""
from fractions import Fraction as F
from itertools import product
from math import isclose, sqrt
from random import Random


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def scale(c, x):
    return tuple(c*a for a in x)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def norm(x):
    return sqrt(dot(x, x))


def small(a, b):
    return isclose(a, b, rel_tol=2.e-10, abs_tol=2.e-10)


def direction(rng):
    v = tuple(rng.gauss(0, 1) for _ in range(3))
    return scale(1/norm(v), v)


def cone_excision():
    # M = {t < h+|x|}. For the fixed closed ball K of radius h+2*b,
    # escaping targets have limiting t = h+|x|, |x| <= b.
    # A graph supported in int K equals c+a.x near all maximizing feet.
    # At a=0 the whole sphere |x|=b maximizes. The tilted hyperplane
    # selects the direction -a/|a|, and only that direction.
    rng = Random(58912)
    n = 0
    for h, b, c, slope in product((1., 3., 9.), (.5, 1., 2., 3.),
                                   (-.02, 0., .02), (0., .001, .01, .02)):
        unit = direction(rng)
        a = scale(slope, unit)
        w = sqrt(1-slope*slope)
        v = scale(-b, unit)
        t = h+b
        max_time = (t-c-dot(a, v))/w
        # x0 is the spatial label, sqrt(U.U with timelike sign) = 1.
        x0 = add(v, scale(-max_time/w, a))
        start = c+dot(a, x0)
        assert small(start+max_time/w, t)
        assert small(norm(add(add(x0, scale(max_time/w, a)), scale(-1, v))), 0.)
        assert norm(x0) < h+2*b
        assert small((t-start)**2-dot(a, a)*(max_time/w)**2, max_time**2)
        for j in range(96):
            r = b if j < 48 else rng.uniform(0., b)
            x = scale(r, direction(rng))
            time = (h+r-c-dot(a, x))/w
            loss = ((1+slope)*(b-r)+slope*r+dot(a, x))/w
            assert small(max_time-time, loss) and loss >= -1.e-10
            if slope == 0 and r == b:
                assert small(max_time, time)
            elif slope > 0 and r == b:
                assert time < max_time
                q = add(x, scale(-1., v))
                assert small(loss, slope*dot(q, q)/(2*w*b))
            # Normal segment up to any proper fraction remains in M,
            # in D(K) above t=0, and has full lifetime at the limiting tip.
            frac = (j+1.)/97
            pt = add(x0, scale(frac*max_time/w, a))
            tt = start+frac*max_time/w
            assert tt < h+norm(pt)
            assert tt+norm(pt) < h+2*b
            n += 1
    return n


def inverse_estimate():
    # Two supported maxima on distinct surfaces allow recovery of the slope.
    n = 0
    for u, v, C, c in product(range(16), range(16), range(14), range(1, 12)):
        if c*u*u <= C*(v*v+v*u):
            assert c*u <= (c+2*C)*v
            n += 1
    return n


def packing():
    # Clear denominators to test the actual two-ball contradiction and
    # compare to the obstruction if the 3/10 coefficient is weakened.
    n = 0
    for r, t, L in product(range(1, 12), range(10, 181, 5), range(10, 181, 4)):
        if 10*r <= min(t, L):
            ratio = (1+F(r, t))*(1+F(r, L))
            assert ratio <= F(121, 100) and ratio**3 < 4
            assert (2*ratio)**3 > 4
            n += 1
    return n


def supports():
    # Flat upper support of h, and finite lower support of u.
    # The first eigenvalue is L/(r*(r+L)), the exact sharp threshold.
    n = 0
    for r, L, i, j in product(range(1, 20), range(1, 18), range(1, 14), range(1, 6)):
        k = F(L, r*(r+L))
        b = F(r*i, i+1)
        gap = 1/b-F(1, r+L)
        assert gap > k and gap**3 > k**3
        # A trace constraint alone would permit very small determinant.
        tiny = k*F(1, 2**j)
        det = tiny*((3*k-tiny)/2)**2
        assert det < k**3
        n += 1
    return n


def proper_time():
    # Flat point volume and incoming spherical focusing.
    n = 0
    for t0, s, L in product(range(1, 15), range(1, 18), range(1, 21)):
        end = t0+s
        upper = F(3, t0)+F(3, L)
        for energy in (F(3, t0)-F(3, end), F(3, L)-F(3, s+L)):
            assert 0 <= energy <= upper
            n += 1
    return n


def singular_riccati():
    # Positive point volume at the end, finite shape energy on every tail,
    # and unbounded tidal primitive in a trace-free matrix model.
    n = 0
    last_b_sq = 0
    for i in range(1, 501):
        p = F(i, i+1)
        t = 2*p/(1+p*p)
        u = (1-p*p)/(1+p*p)
        assert t*t+u*u == 1
        z = t*(1-u)
        dz = 1-u+t*t/u
        theta, dtheta = 3/t-z, -3/(t*t)-dz
        b2 = (dz+2*z/t-z*z/3)/2
        assert 2 < theta < 3/t
        assert theta**2/3+2*b2+dtheta == 0
        assert b2 > last_b_sq
        assert F(1, 8) < b2*u < 4
        last_b_sq = b2
        n += 1
    assert last_b_sq > 200
    return n


if __name__ == "__main__":
    results = [f() for f in (cone_excision, inverse_estimate, packing,
                             supports, proper_time, singular_riccati)]
    print("Normal selection cases", results, "total", sum(results))
