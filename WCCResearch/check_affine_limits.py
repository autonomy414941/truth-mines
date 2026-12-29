"""Checks for affine-limits.md. The inequalities are tested, not the GR evolution."""
from fractions import Fraction as F
from math import log, sqrt


def chord_checks():
    count = 0
    for m in range(1, 25):
        lifetime = F(m, 7)
        for n in range(1, 20):
            r = lifetime*n/20
            comp = lambda x: x/(1+x)
            assert comp(lifetime)-comp(r) <= 1-r/lifetime
            for k in range(1, 17):
                t = r*k/16
                u = t/lifetime
                # A nonnegative concave square root of screen area.
                root = 1-u+F(1, 3)*u*(1-u)
                assert root*root >= (1-r/lifetime)**2
                # Jacobian of the backwards area projection. A zero initial
                # screen factor corresponds to a critical projection.
                for j in range(5):
                    a = F(j, 4)
                    j0 = a*a
                    assert (a*(1-u)+u*(1-u))**2 >= (1-r/lifetime)**2*j0
                    count += 1
    return count


def model_checks():
    count = 0
    for k in range(1, 90):
        # Exact Euler exponents for the two tidal eigenvalues.
        c = k/360
        roots = [(1-sqrt(1-4*c))/2, (1-sqrt(1+4*c))/2]
        for power, tidal in zip(roots, (c, -c)):
            assert abs(power*(power-1)+tidal) < 1.e-14
            assert 1-2*power > 0
        assert roots[0]+roots[1] > 0
        # At r=1-v the point solution is proportional to r^p-r^(1-p).
        for n in range(2, 23):
            r = 2.**(-n)
            z = []
            for p in roots:
                a = (r**p-r**(1-p))/(1-2*p)
                av = ((1-p)*r**(-p)-p*r**(p-1))/(1-2*p)
                assert a > 0
                z.append(av/a)
            assert -2/r <= sum(z) <= 2/(1-r)
            # Endpoint radial scale and logarithmic one-sided comparison.
            d = (1-r)*r
            assert r/2 <= d <= r
            assert 1+n*log(2) <= 1-log(d) <= 1+(n+1)*log(2)
            # A unit H^1_0 bump of height sqrt(r) on the dyadic strip
            # has pairing at scale r^(beta-1/2)*log(e/r)^(-gamma).
            for b, gamma in ((.5,.5), (.5,.55), (.9,0), (1.,1.), (1.,1.1)):
                w = d**b*(1-log(d))**(-gamma)
                scale = r**(b-.5)*(1+n*log(2))**(-gamma)
                pairing = sqrt(r)*r*w/r**2
                assert .4*scale < pairing <= 1.000001*scale
                # Multiplying by a cutoff with derivative 1/r has
                # the same L^1 dyadic scale as the Z^2 term.
                assert r*w*abs(z[0])/r <= 4*r**(b-1)*(1+n*log(2))**(-gamma)
                count += 1
    return count


def relative_checks():
    for k in range(1, 25):
        # The square-root flux power yields the dyadic ratio below 1.
        alpha = k/100
        assert 2**(2*alpha-.5) < 1
        # Convergence in compactified lengths does not imply convergence
        # of the length in L^1. A tail of measure 1/n at length n suffices.
        n = 2**k
        assert (n/(n+1)-.5)**2/n <= .25/n
        assert (n-1)/n >= .5
    return 24


if __name__ == "__main__":
    print("backward area and compactification", chord_checks())
    print("tidal scale, weights and endpoint cutoffs", model_checks())
    print("relative lifetime and moment examples", relative_checks())
