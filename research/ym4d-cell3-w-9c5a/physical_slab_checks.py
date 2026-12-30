"""Finite diagnostics for physical_slab.md. Only integer/rational arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import prod


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mul(u, v):
    a, b, c, d = u
    x, y, z, w = v
    return (a*x-b*y-c*z-d*w, a*y+b*x+c*w-d*z,
            a*z-b*w+c*x+d*y, a*w+b*z-c*y+d*x)


def conj(u):
    a, b, c, d = u
    return a, -b, -c, -d


def dist2(u, v):
    return sum((x-y)**2 for x, y in zip(u, v))


def stereo(a, b, c):
    d = a*a+b*b+c*c
    out = tuple(v/(1+d) for v in (1-d, 2*a, 2*b, 2*c))
    assert dot(out, out) == 1
    return out


one = (F(1), F(0), F(0), F(0))
xaxis = (F(0), F(1), F(0), F(0))


def seam():
    # A compact noncommutative periodic field in the stated tree gauge.
    r = 3
    sites = list(product(range(r), repeat=4))
    def shift(x, i):
        return x[:i]+((x[i]+1) % r,)+x[i+1:]
    def corner(u, x, i, j):
        return mul(mul(u[x, i], u[shift(x, i), j]),
                   conj(mul(u[x, j], u[shift(x, j), i])))
    def winding(u, i):
        z = (0,)*4
        y = one
        for _ in range(r):
            y = mul(y, u[z, i])
            z = shift(z, i)
        return y
    a = F(1, 2**10)
    # The maximal other winding points in direction x.
    hs = [stereo(a, a, 0), stereo(2*a, 0, 0), stereo(0, 0, a), stereo(a, 0, a)]
    u = {(x, i): (hs[i] if x[i] == r-1 else one)
         for x in sites for i in range(4)}
    z = (2, 1, 0, 0)
    u[z, 0] = mul(u[z, 0], stereo(0, a*a, 0))
    assert all(winding(u, i) == hs[i] for i in range(4))
    rot = stereo(F(1, 2**16), 0, 0)
    def shear(v, g):
        return {(x, i): (mul(g, h) if i == 0 and x[0] == r-1 else h)
                for (x, i), h in v.items()}
    v = shear(u, rot)
    assert shear(v, conj(rot)) == u
    assert winding(v, 0) == mul(rot, hs[0])
    assert all(winding(v, i) == winding(u, i) for i in range(1, 4))
    inc = []
    for x in sites:
        for i, j in product(range(4), repeat=2):
            if i == j:
                continue
            p, q = corner(u, x, i, j), corner(v, x, i, j)
            if 0 not in (i, j) or x[0] != r-1:
                assert p == q
            inc.append(dist2(p, q))
    assert 0 < max(inc) < 1000*a*a*dist2(rot, one)
    # Changing one seam bond instead loses the commutator gain.
    broken = u.copy()
    broken[z, 0] = v[z, 0]
    assert dist2(corner(broken, z, 0, 1), corner(u, z, 0, 1)) == dist2(rot, one)
    # Perpendicular small holonomy can have zero first derivative.
    y = stereo(0, a, 0)
    assert mul(rot, y)[0] == mul(conj(rot), y)[0] < y[0]
    # Traceless, perpendicular and large would break (4) without eligibility.
    perp = (0, 0, 1, 0)
    assert mul(rot, perp)[0] == perp[0] == 0
    assert dist2(mul(xaxis, perp), mul(perp, xaxis)) == 4
    # The chosen sign must be allowed to depend on the starting angle.
    mid = stereo(F(1, 7), 0, 0)
    double = mul(mid, mid)
    assert mul(conj(double), mid)[0] == mid[0]
    assert mul(double, mid)[0] != mid[0]
    print("periodic 3^4 seam, inverse, ordered plaquettes and three angular failures: OK")


def transfer():
    # For P^n=rho I+(1-rho) vv^T and F diagonal, compute the trace
    # with two readings.  If <v,Fv>=0 the subtracted mean is zero
    # whenever tr F=0.  v is strictly positive in these examples.
    for k in (2, 4, 16, 256, 65536):
        rho, j = F(1, k), k*k
        eps = F(1, k**4)
        prob = (1-eps, eps/j)  # squared entries of v, with multiplicities 1,j
        assert prob[0]+j*prob[1] == 1
        r1, r2 = 1+j*rho, 1+j*rho**2
        cov = (j*rho**2+2*rho*(1-rho)*eps)/r2
        assert r1 == k+1 and r2 == 2
        assert F(1, 2) < cov <= F(1, 2)+F(1, k**5)
    # Two-state center-odd counterexample at half-time weight 1/2.
    assert 2*F(1, 2)/(1+F(1, 2)**2) == F(4, 5)
    # The sign loss estimate with an antisymmetric part of a real insertion.
    # For a cube root of unity, cos(2pi/3)=-1/2.  The real part
    # rather than the modulus of the difference has the linear bound.
    for w in (F(1, 10), F(1, 1000)):
        # circulant P=(1-2w)I+w(S+S^T), A=w(S-S^T)
        assert (1-3*w) > 0 and 3*w*w > 0
        # Cancellation of a small complex phase can fail for the modulus.
        a = F(1, 16)
        e = 2*a*a/(1+a*a)
        assert 2*e > e*e  # |exp(i theta)-1|^2 > (1-cos theta)^2
    # Constants after the low/high split.
    eta = F(1, 32)
    assert 1-2*eta**2 > 4*eta
    for h in (1, 8, 27, 64, 1000):
        for c in (F(1), F(1, 80), F(1, 10**6)):
            q = max(4096, 128*h/c)
            assert 4/q <= eta**2
            assert 8*h*(c/(32*h)+4/q)+8*c/32 <= 3*c/4
    # Coordinatewise doubling for a nontrivial separable transfer law
    # Z(l_1,...,l_4) = product_i (1+p^l_i)^(V/l_i).
    n = 2
    def z(shape):
        vol = prod(shape)
        return prod((1+F(1, 2)**v)**(vol//v) for v in shape)
    lines = (2*n)**3
    r1 = (1+F(1, 2)**n)**lines
    assert r1 <= z([n]+[2*n]*3)**2/z([2*n]*4) <= z([n]*4)**16/z([2*n]*4)
    print("earlier heat, odd signal, neutral rank, tail constants and doubling: OK")


def powers():
    t, rot, resolution = -F(1, 2), -F(1, 3), -F(11, 24)
    assert rot < t/2
    assert rot+t/2 < t
    assert t < resolution < 2*rot-t/2
    assert 1+t+rot+t/2 == -F(1, 12)
    assert max(1+2*t+rot, 1+3*t, 1+4*t, 2*t) < 0
    assert F(3, 10)/12 == F(1, 40)
    print("cost, resolution, angle and phase constants: OK")


if __name__ == "__main__":
    seam()
    transfer()
    powers()
