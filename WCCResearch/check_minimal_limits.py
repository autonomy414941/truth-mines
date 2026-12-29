"""Algebra and examples for minimal-limits.md, not a check of the evolution."""
from math import acosh, pi, sinh, sqrt
from fractions import Fraction as F


def flat_volume(t, s):
    if s >= t:
        return pi*t**4/3
    if s <= 0:
        return 0.
    root = sqrt((t-s)*(t+s))
    return pi/6*(2*t**4-t*(2*t*t-5*s*s)*root-3*s**4*acosh(t/s))


def flat_density(t, s):
    if not 0 < s < t:
        return 0.
    return 2*pi*s*(t*sqrt((t-s)*(t+s))-s*s*acosh(t/s))


def flat_checks():
    count = 0
    for t in (.25, 1., 5., 32.):
        for j in range(1, 251):
            s = t*j/200
            v = flat_volume(t, s)
            a = flat_density(t, s)
            assert 0 < v <= 4*pi*t**3*s/3
            assert 0 <= a <= 4*pi*t**3/3
            assert s*a < 4*v
            assert a <= 2*pi*t*t*s
            if j != 200:
                h = t*1.e-5
                fd = (flat_volume(t, s+h)-flat_volume(t, s-h))/(2*h)
                assert abs(fd-a) < 1.e-7*t**3
            for k in range(1, 20):
                lam = k/20
                assert flat_volume(t, s*lam) > lam**4*v
                count += 1
        s = t*1.e-4
        assert abs(flat_volume(t, s)/(pi*t*t*s*s)-1) < 2.e-6
        assert abs(flat_density(t, s)/(2*pi*t*t*s)-1) < 2.e-6
        # The integrated gradient over 0 < u < s by the change r^2=t^2-u^2.
        # At p=2 the radial density in u is 4*pi*(t^2-u^2)^(3/2)/u.
        for j in range(1, 11):
            z = t*2.**(-j)
            l1 = 4*pi*(t*t*z-z**3/3)
            assert 0 < l1 <= 4*pi*t*t*z
            assert (t*t-z*z)**1.5 >= .6*t**3
    return count


def comparison_checks():
    count = 0
    for i in range(1, 31):
        for j in range(1, 30):
            # Model concavity comparisons for the cube root of the Jacobian.
            r = F(i, 31)
            lam = F(j, 30)
            f = lambda x: x*(1-x/3)
            g = lambda x: 1+x/3-x**2/4
            assert lam*f(lam*r)**3 >= lam**4*f(r)**3
            assert g(r)**3 <= (1+r/3)**3
            # At radius r/2 through r the log Jacobian deficit exceeds 1.
            assert 3/r-3*(1-2*r/3)/f(r) >= 1
            # The truncation test for the spatial divergence inequality.
            u = F(i, j)
            nu = sqrt(1+u*u)
            assert 0 <= u-u*u/nu <= .5
            for k in range(1, 20):
                # A height cap alone allows a linear volume profile, while
                # timelike angular collapse removes its nonzero end slope.
                assert lam > lam**4
                eps = F(k, 20)
                w = min(eps, max(F(0), u-r))
                assert w/u <= min(1, eps/u)
                count += 1
    for j in range(1, 12):
        b = 2.**(-j)
        cap = pi*(sinh(2*b)-2*b)
        assert 4*pi*b**3/3 <= cap < 1.06*4*pi*b**3/3
    return count


if __name__ == "__main__":
    print("flat comparisons", flat_checks())
    print("concavity and truncation checks", comparison_checks())
