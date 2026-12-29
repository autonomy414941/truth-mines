"""Independent tests for the critical optical argument.

The 4D mixed identities including off-shell Ricci residuals are checked
separately in Research/Incoming/check_boost.py. This file tests the new
planar steps, the propagated connection and the integration exponents.
"""

from fractions import Fraction as Q
from random import Random

import numpy as np
import sympy as s


rng = Random(4560198)
I = range(2)


def value():
    return s.Rational(rng.randint(-8, 8), rng.randint(1, 6))


def mat(r=2, c=2):
    return s.Matrix(r, c, lambda _i, _j: value())


def sym(a):
    return (a+a.T)/2


def tf(a, g):
    return a-g*(g.inv()*a).trace()/2


def conn(g, dg):
    gi = g.inv()
    return [gi*s.Matrix(2, 2, lambda l, j:
            (dg[i][l, j]+dg[j][l, i]-dg[l][i, j])/2) for i in I]


def cnum(x):
    return x[0]+s.I*x[1]


def complex_derivs(j):
    return ((cnum(j[:, 0])-s.I*cnum(j[:, 1]))/2,
            (cnum(j[:, 0])+s.I*cnum(j[:, 1]))/2)


def planar():
    # Use a completely arbitrary real 2-jet of an orientation-preserving
    # angular map. The angular metric equals the conformal factor times
    # the pullback of the flat metric. Check covariant and complex formulas.
    j = mat()
    while j.det() == 0:
        j = mat()
    if j.det() < 0:
        j[:, 0] *= -1
    dd = [sym(mat()) for i in I]
    dj = [s.Matrix(2, 2, lambda a, b: dd[a][i, b]) for i in I]
    lam, dl = 1+value()**2, mat(2, 1)
    g = lam*j.T*j
    gi = g.inv()
    dg = [dl[i]*j.T*j+2*lam*sym(j.T*dj[i]) for i in I]
    gc = conn(g, dg)
    f, df, ddf = 1+value()**2, mat(2, 1), sym(mat())
    V, dV = mat(2, 1), mat()
    xi = df/f-V/2
    dxi = ddf/f-df*df.T/f**2-dV/2
    x = gi*(df-f*V/2)
    dx = s.Matrix.hstack(*(gi*(ddf[:, i]-df[i]*V/2-f*dV[:, i]/2
                                       -dg[i]*x) for i in I))
    cov = s.Matrix.hstack(*(dx[:, i]+gc[i]*x for i in I))
    ck = tf(sym(g*cov), g)
    grad = s.Matrix.hstack(*(dxi[:, i]-gc[i].T*xi for i in I))
    mix = tf(sym(grad)+xi*xi.T, g)
    assert ck == f*(mix+tf(sym(V*xi.T), g)/2)

    # Exterior derivative of (X pushed by Psi) dPsi. In particular the
    # map's two second-derivative terms have potentially opposite signs.
    a, b = complex_derivs(j)
    mu = s.cancel(b/a)
    assert 0 <= s.simplify(mu*s.conjugate(mu)) < 1
    u = j*x
    du = [dj[i]*x+j*dx[:, i] for i in I]
    da, db = zip(*(complex_derivs(t) for t in dj))
    dz = [da[i]*cnum(u)+a*cnum(du[i]) for i in I]
    dmuz = [db[i]*cnum(u)+b*cnum(du[i]) for i in I]
    lhs = (dz[0]+s.I*dz[1]-dmuz[0]+s.I*dmuz[1])/2
    rhs = cnum((j*gi*ck*j.adjugate())[:, 0])
    assert s.expand(lhs-rhs) == 0
    # B = (partial Psi)^2 (Id + mu conjugation) g^{-1}.
    q = gi*df
    assert s.expand(a*cnum(j*q)-a**2*(cnum(q)+mu*s.conjugate(cnum(q)))) == 0


def propagated():
    # At a point with normal angular coordinates, chi and its first
    # derivatives are arbitrary. The screen frame may rotate in space.
    g0 = s.eye(2)
    chi = sym(mat())
    dchi = [sym(mat()) for i in I]
    star = s.Matrix([[0, -1], [1, 0]])
    omega = mat(2,1)
    dex = [omega[i]*star for i in I]
    # v derivative of the Christoffel symbols by direct differentiation.
    dc = conn(g0, [2*m for m in dchi])
    e1, e2 = g0[:, 0], g0[:, 1]
    def av(i):
        de1 = dex[i]*e1
        dde1 = -dchi[i]*e1-chi*de1
        return (e2.dot(2*chi*de1+dde1+dc[i]*e1)
                -(chi*e2).dot(de1))
    dav = s.Matrix([av(i) for i in I])
    divchi = s.Matrix([sum(dchi[j][j,i] for j in I) for i in I])
    f = divchi-s.Matrix([dchi[i].trace() for i in I])
    assert dav == -star*f
    # Hodge star on covectors is density times rotation times inverse metric.
    dstar = chi.trace()*star-2*star*chi
    nu = mat(2,1)
    dxiv = f+chi.trace()*nu
    assert dstar*omega+star*dav-dxiv == dstar*omega-chi.trace()*nu
    # Remove the derivative of the target time using the weighted trace.
    h, a = 1+value()**2, 1+value()**2
    hv, theta = value(), chi.trace()/a
    tv = -(chi*chi).trace()/a
    terminal = hv*theta+h*tv+chi.trace()*h*theta
    assert hv*theta-terminal == h/a*((chi*chi).trace()-chi.trace()**2)


def hardy():
    rng1 = np.random.default_rng(8670)
    for n in (6, 63, 97, 228):
        for _ in range(90):
            width = np.exp(rng1.uniform(-14, 6, n))
            rem = width[::-1].cumsum()[::-1]
            chi, f = np.exp(rng1.uniform(-8, 8, (2,n)))
            lhs = np.dot(np.cumsum(chi*f*width)**2, width)
            rhs = np.dot(rem*chi**2, width)*np.dot(f**2, width)
            assert lhs <= rhs*(1+1.e-12)
    # The borderline model obeys sup integral |v| chi^2 -> 0 but does
    # not have bounded unweighted integral of |chi| along the rays.
    for n in range(4, 18):
        k = np.arange(n, 2**n)
        assert (1/k**2).sum() <= 1/(n-1)
        assert (1/k).sum() >= np.log(2**n/n)


def two_scales():
    # Planar harmonics of large angular/longitudinal frequency ratio.
    # f is normalized by its longitudinal derivative. The angular matrix
    # is constant here, so the right hand source is exactly du T.
    for p in range(13):
        for q in range(14):
            nu, omega = 2**p, 2**q
            Z = Q(nu, omega)
            T = Q(nu**2, 2*omega**2)
            for j in (1, 5, 9):
                delta = Q(1, 2**j)
                r = delta/omega
                if nu*r < 1:
                    assert Z < 1/delta
                else:
                    assert Z <= 2*delta*T
            assert Z**2 == 2*T
    # Quasiconformal example with unbounded absolute derivative or
    # inverse. On each centred disk the normalized derivative is close
    # in fixed moments, no matter how large the absolute distortion.
    radii = np.exp(-np.arange(1, 421, 15))
    nodes, weights = np.polynomial.legendre.leggauss(120)
    b = (1+nodes)/2
    for epsilon in (-.018, .018):
        for radius in radii:
            normalized = radius**epsilon
            derivative = (1+epsilon/2)*(radius*b)**epsilon
            ratio = (normalized/derivative)**2
            err = (weights@(b*abs(ratio-1)**6))**(1/6)
            assert err < 5*abs(epsilon)
        assert max(normalized,1/normalized) > 1000


def powers():
    p = Q(15,8)
    assert 1/p == Q(1,2)+Q(1,30)
    assert 2*(1/p-Q(1,3)) == Q(2,5) < Q(5,6)
    assert (1+Q(3,13))*p == 3*(1-Q(3,13)) == Q(30,13)
    assert p < Q(9,4) < Q(30,13)
    assert Q(4,9)+Q(1,36) < Q(10,21)
    assert Q(3,8)+Q(1,4)*Q(10,21)+Q(1,168) == Q(1,2)
    assert Q(1,8)+Q(1,2) == Q(5,8) < 1
    for terminal_log in (1.e3,1.e27,1.e100):
        f = terminal_log
        for i in range(700, -1, -1):
            f = (i+1)+5*f/8
        assert abs(f-1/(1-5/8)**2) < 1.e-11


if __name__ == "__main__":
    for _ in range(64):
        planar()
        propagated()
    print("64 exact planar integrating factors, trace-free equations and frame jets passed")
    hardy()
    two_scales()
    print('182 frequency pairs and 56 normalized disk distortion tests passed')
    powers()
    print("360 weighted ray checks, borderline model, exact exponents and iteration passed")
