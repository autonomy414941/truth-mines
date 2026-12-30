"""Null transport and solid angle checks. No claimed control of Einstein evolution."""
from fractions import Fraction as F
import mpmath as mp


def sky():
    count = 0
    # Flat timelike observer and two cuts with nontrivial Doppler factors.
    # n is the past spatial unit direction in the unboosted frame.
    for i in range(-13, 14):
        q = F(i, 14)
        b, g = 2*q/(1+q*q), (1+q*q)/(1-q*q)
        total = 0
        for j in range(-48, 48):
            n, n1 = F(j, 48), F(j+1, 48)
            e, e1 = g*(1+b*n), g*(1+b*n1)
            total += (n1-n)/(2*e*e1)
            for k in range(1, 9):
                r0, r1 = F(k+1, 2), F(k, 3)
                alpha0, alpha1 = (e*r0)**2, (e*r1)**2
                jac = (r1/r0)**2
                assert alpha1 == jac*alpha0 and alpha0 > alpha1
                for h in (F(0), F(1, 3), F(-4, 5)):
                    v, gamma = 2*h/(1+h*h), (1+h*h)/(1-h*h)
                    # Later observer with boost in z. Unit energy length changes,
                    # intrinsic R for the gradient normalization stays fixed.
                    kappa = gamma*(1+v*n)
                    norm = kappa/e
                    ell = r1*kappa
                    assert ell**2/norm**2 == alpha1
                    # The aberration cosine is the gradient direction.
                    assert (n+v)**2/(1+v*n)**2 + (1-n*n)/kappa**2 == 1
                    count += 1
        assert total == 1
    return count


def tides():
    # Nonzero trace-free screen tide diag(1,-1).
    count = 0
    with mp.workdps(42):
        for n in range(1, 44):
            R = (mp.pi-mp.mpf(".001"))*n/44
            alpha = mp.sin(R)*mp.sinh(R)
            prev = 0
            for j in range(1, 43):
                t = R*j/43
                r = R-t
                at_q = mp.sin(r)*mp.sinh(r)
                j1 = mp.cos(t)-mp.sin(t)*mp.cot(R)
                j2 = mp.cosh(t)-mp.sinh(t)*mp.coth(R)
                assert abs(j1*j2*alpha-at_q) < mp.mpf("1e-36")
                assert j1*j2/(r*r) >= prev
                assert j1*j2/(r*r) < 1/alpha
                prev = j1*j2/(r*r)
                for c in (1, mp.mpf(".25"), mp.mpf("1.23")):
                    assert abs((j1*j2)/(at_q/(c*c))-c*c/alpha) < mp.mpf("1e-35")
                    count += 1
    return count


def singular_tide():
    # A twist-free bundle with C>0 in one direction at a flat vertex.
    count = 0
    for c in range(0, 24):
        prev = 0
        for i in range(1, 34):
            r = F(1, 2**i)
            t = 1-r
            # J = t * (diag(c,0) + (1/t-1)*I).
            jac = (c*t+r)*r
            ratio = jac/r**2
            assert ratio == 1+(2**i-1)*c
            if i > 1:
                assert (ratio == prev) == (c == 0)
            prev = ratio
            count += 1
    return count


def young():
    # Cauchy/Young inequalities. Tangent form with integer exponents.
    count = 0
    for y in range(35):
        for k in range(45):
            assert 2*y**3 + k**3 - 3*k*y**2 == (k-y)**2*(k+2*y)
            assert 2*y**3 + k**3 >= 3*k*y**2
            count += 1
    for n in range(1, 21):
        for j in range(1, 60):
            roots = [(i*j+3*i*i) % 17 for i in range(n)]
            A, I = sum(x*x for x in roots), sum(x**3 for x in roots)
            assert A**3 <= n*I**2
            assert (A**3 == n*I**2) == (len(set(roots)) == 1)
            count += 1
    return count


if __name__ == '__main__':
    checks = [f() for f in [sky, tides, singular_tide, young]]
    print("Sky test groups", checks, "total", sum(checks))
