#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent checks for the stress doubling argument.

Requires Python 3, NumPy, SciPy and SymPy. No input files or Monte Carlo data.
All distances are nonzero. Exponentials are scaled before integration. The
exact group calculations and the floating-point regression tests are separate.
"""

from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import exp, factorial, isclose, log, pi, sqrt
import json
import numpy as np
import scipy.integrate as quad
import scipy.special as sp
import sympy as sy


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def exact_group():
    """Derive transverse weights by taking the actual tensor components."""
    g = sy.diag(1, -1, -1, -1)
    x = sy.Symbol('x', positive=True)
    p = sy.Matrix([1, -sy.sqrt(x), 0, 0])  # lower indices
    P = p*p.T - (1-x)*g
    idx = range(4)
    for spin in [0, 2]:
        def tensor(i, j, k, l):
            if spin == 0:
                return P[i,j]*P[k,l]
            return (P[i,k]*P[j,l]+P[i,l]*P[j,k])/2 - P[i,j]*P[k,l]/3
        W = sy.expand(sum(tensor(i,j,i,j) for i in idx for j in idx))
        U = sy.expand(sum(tensor(0,j,0,j) for j in idx))
        price = sy.factor((1-5*x)*W + 8*U)
        expected = (1-x)*(3-6*x+15*x*x) if spin == 0 else 5*(1-x)**3
        require(sy.expand(price-expected) == 0, "boost weight")
        require(W.subs(x, 1) == 2*U.subs(x, 1), "light limit")
        for j, k, l in product(idx, repeat=3):
            require(sy.simplify(sum(g[i,i]*p[i]*tensor(i,j,k,l) for i in idx)) == 0,
                    "transversality")

    # Check for a possible extra lightlike polarization directly. At p=(1,-1,0,0)
    # intersect the two null rotation kernels on the full symmetric tensor space.
    q = p.subs(x, 1)
    basis = list(combinations_with_replacement(idx, 2))
    X = sy.symbols("c0:10")
    T = sy.zeros(4)
    for k, (i, j) in enumerate(basis):
        T[i,j] = T[j,i] = X[k]
    blocks = []
    for a in [2, 3]:
        y = sy.eye(4)[:, a]
        B = (q*y.T - y*q.T)*g
        require(B*q == sy.zeros(4, 1) and B**3 == sy.zeros(4), "null generator")
        blocks += list(B*T + T*B.T)
    J = sy.Matrix(blocks).jacobian(X)
    require(J.rank() == 8, "two invariant symmetric tensors")
    Jc = J.col_join((T*g*q).jacobian(X))
    require(Jc.rank() == 9, "only p p conserved")
    pp = sy.Matrix([(q*q.T)[i,j] for i,j in basis])
    require(Jc*pp == sy.zeros(Jc.rows, 1), "missing null vector")

    # Boost divergence for f_i=E p_i/(r^2+d^2), no mass-shell disintegration.
    E, d = sy.symbols("E d", positive=True)
    v = sy.symbols('p1:4')
    r2 = sum(z*z for z in v)
    den = r2+d*d
    div = sum(z*sy.diff(E*z/den, E)+E*sy.diff(E*z/den,z) for z in v)
    require(sy.cancel(div-(r2+E**2)/den-2*E**2*d**2/den**2) == 0, "regularization")
    return dict(transverse_checks=128, null_dimension_before=2, null_dimension_after=1)


def chart_pairs(ids):
    """All partitions into singles and equal-coordinate pairs for f(|x|^2)."""
    if not ids:
        yield 0, ()
        return
    head, rest = ids[0], ids[1:]
    for blocks, singles in chart_pairs(rest):
        yield blocks+1, (head,)+singles
    for j, e in enumerate(rest):
        if head == e:
            for blocks, singles in chart_pairs(rest[:j]+rest[j+1:]):
                yield blocks+1, singles


DIRS = range(4)
JET = [()]+[(i,) for i in DIRS]+list(combinations_with_replacement(DIRS, 2))
SIGN = np.array([(-1)**(int(i == 3)+int(j == 3)) for i, j in product(DIRS, repeat=2)])
IDXS = {s: i for i,s in enumerate(sorted({tuple(sorted(i+j)) for i in JET for j in JET}))}
PARTS = [list(chart_pairs(s)) for s in IDXS]
LOOKUP = np.array([[IDXS[tuple(sorted(i+j))] for j in JET] for i in JET])
ADJOINT = np.array([(-1)**len(j) for j in JET])


def jets(x, m):
    """Two ends (phi, grad phi, Hess phi), multiplied by exp(m r)."""
    r = np.linalg.norm(x)
    if m == 0:
        F = [(-1)**k*factorial(k)/(4*pi*pi*r**(2+2*k)) for k in range(5)]
    else:
        F = [(-0.5)**k*(m/r)**(1+k)*sp.kve(k+1,m*r)/(4*pi*pi) for k in range(5)]
    vals = []
    for plist in PARTS:
        v = 0.
        for k, single in plist:
            a = (2**k)*F[k]
            for i in single:
                a *= x[i]
            v += a
        vals.append(v)
    return np.array(vals)[LOOKUP]*ADJOINT


@lru_cache(None)
def labels(m, xi):
    def pair(u,v):
        # Coefficient matrix for a symmetric Wick product.
        M = np.zeros((15,15))
        a, b = JET.index(tuple(sorted(u))), JET.index(tuple(sorted(v)))
        M[a,b] += 0.5
        M[b,a] += 0.5
        return M
    def grad(i,j):
        return pair((i,), (j,))
    def Hess(i,j):
        return 2*(grad(i,j)+pair((), (i,j)))
    tr = sum(grad(a,a) for a in DIRS) + m*m*pair((),())
    box = sum(Hess(a,a) for a in DIRS)
    return np.array([grad(i,j)-0.5*(i == j)*tr+xi*((i == j)*box-Hess(i,j))
                     for i,j in product(DIRS,repeat=2)])


def time(t):
    return np.array([0., 0., 0., t])


def two(t, m, xi):
    """Full reflected sum times exp(2mt) via all pair Wick contractions."""
    A = labels(m,xi)
    L = jets(time(t), m)
    vals = 2*np.trace(A@L@A@L.T, axis1=1, axis2=2)*SIGN
    require(min(vals) >= -1e-10*sum(abs(vals)), "wrong reflected signs")
    return float(sum(vals))


def three(t, r, m, xi):
    """The three-cycles before any tensor inequalities, scaled by exp(m(t+2d))."""
    A = labels(m,xi)
    x, z, y = time(t/2), time(-t/2), np.array([r,0.,0.,0.])
    K, L, H = (jets(a-b,m) for a,b in ((x,y),(y,z),(z,x)))
    return float(8*SIGN@np.trace(A@K@A[-1]@L@A@H, axis1=1,axis2=2))


def compact_formula(t, r, m):
    """A second, smaller computation for canonical stress (no Hessian fields)."""
    def G(x):
        idx = [1,2,3,4,0]
        scale = np.diag([1.,1.,1.,1.,m])
        return scale@jets(x,m)[np.ix_(idx,idx)]@scale
    F = G(time(t))@np.diag([1,1,1,-1,1])
    require(np.allclose(F,F.T) and np.min(np.linalg.eigvalsh(F)) >= -1e-12*np.linalg.norm(F),
            "radial Gram positivity")
    B = 0.5*F.copy()
    B[:4,:4] += np.eye(4)*np.trace(F[:4,:4])/2
    B[-1,-1] *= 2
    Z = G(np.array([-r,0.,0.,t/2]))
    return float(2*np.trace(B@F)), float(-4*np.trace(B@Z@Z.T))


def logarithmic_slope(t,m,xi):
    """Five-point derivative of log C after removing the known exponential."""
    h = t/2500
    def f(j):
        return log(two(t+j*h,m,xi))
    return 2*m-(8*(f(1)-f(-1))-(f(2)-f(-2)))/(12*h)


def midplane(t,m,xi):
    """Compare the flux integral to -C' with all Wick and continuum factors."""
    v2 = two(t,m,xi)
    ell = logarithmic_slope(t,m,xi)
    slope = ell*t
    require(slope >= 6-1e-6, "Lorentz inequality")
    # m=0 uses the full algebraic tail. Near infinity the massive kernel is
    # exponentially small; avoid evaluating kve outside its useful range.
    width = t/sqrt(1+m*t)
    def kernel(u):
        r = width*u
        d = np.hypot(t/2,r)
        if m*(2*d-t) > 400:
            return np.zeros(2)
        factor = 4*pi*width*r*r*exp(-m*(2*d-t))
        return factor*np.array([-three(t,r,m,xi)/(ell*v2), two(d,m,xi)/v2])
    (flux, integ), err = quad.quad_vec(kernel, 0., np.inf, epsrel=2e-10, epsabs=1e-13)
    require(abs(flux-1) < 1e-7, "midplane flux")
    # K >= |C'|/(sqrt(C(t)) integral C(d)). Integral is measured here
    # in units v2 after scaling the exponential by exp(mt).
    lower = ell/(sqrt(v2)*integ)
    peak = 0.
    for u in [0., 0.031, 0.12, 0.45, 1., 2., 5., 11.]:
        r = width*u
        d = np.hypot(t/2,r)
        tri = three(t,r,m,xi)
        point = abs(tri)/(sqrt(v2)*two(d,m,xi))
        peak = max(peak,point)
        if xi == 0:
            c, small = compact_formula(t,r,m)
            require(isclose(c,v2,rel_tol=1e-11) and isclose(small,tri,rel_tol=1e-11),
                    "canonical trace reduction")
    if xi == 0:
        require(max(peak,lower) < 2*sqrt(2/3)+1e-9, "canonical bound")
    return dict(mt=m*t, xi=xi, t_log_derivative=round(slope,8),
                ward_relative_error=abs(flux-1), sampled_peak=peak, lower_bound=lower)


def maxwell():
    """Exact exterior-square covariance, stress coefficients and midplane cycle."""
    t = sy.symbols("t", real=True)
    basis = [(a,b) for a in DIRS for b in DIRS if a < b]
    n = len(basis)
    z = sy.symbols('z0:6')
    F = sy.zeros(4)
    for k,(a,b) in enumerate(basis):
        F[a,b], F[b,a] = z[k], -z[k]
    T = F*F.T-sy.eye(4)*(F*F.T).trace()/4
    A = [sy.hessian(T[a,b],z)/2 for a,b in product(DIRS,repeat=2)]
    R = sy.diag(*[(-1)**int(b == 3) for a,b in basis])
    require(A[-1]*R == -sy.eye(n)/2, "Euclidean energy sign")
    require(sum(2*(a*a).trace() for a in A) == 36, "Maxwell sum")
    def G(v):
        # Directly differentiate delta_ij/(4*pi^2 |x|^2), then remove
        # the common factor 1/(pi^2 |x|^4). No exterior-square ansatz.
        u = sy.Matrix(v)
        H = sy.eye(4)/2-2*u*u.T/(u.dot(u))
        def kernel(a,b,c,d):
            return (int(b==d)*H[a,c]+int(a==c)*H[b,d]
                    -int(a==d)*H[b,c]-int(b==c)*H[a,d])
        return sy.Matrix([[kernel(*i,*j) for j in basis] for i in basis])
    require(G([0,0,0,1]) == R, "Maxwell reflection")
    for vec in ([0,0,0,1],[2,3,-1,1],[3,4,0,0],[21,7,2,5],[-10,17,0,2]):
        K = G(vec)
        require(K*K.T == sy.eye(n), "Maxwell isometry")
        L = G([-vec[0],-vec[1],-vec[2],vec[3]])
        triple = 8*sum(int(sign)*(a*K*A[-1]*L*a*R).trace() for sign,a in zip(SIGN,A))
        require(triple == -72, "Maxwell Wick triangle")
    # Check criticality with the actual radial integral.
    plane = sy.integrate(4*sy.pi*t**2/(1+t**2)**4,(t,0,sy.oo))
    require(plane == sy.pi**2/8 and 32*plane/8 * (1/sy.Integer(3)) * (6/sy.pi**2) == 1,
            "Maxwell saturation")
    # The first-order relative shift after dropping contact terms.
    L,a = sy.symbols("L a", positive=True)
    ratio = (-sy.Rational(1,10)+sy.Rational(1,18)*a)/(-sy.Rational(1,10))
    c = sy.expand(ratio.subs(a,sy.Rational(6,11)/L))
    require(c == 1-sy.Rational(10,33)/L, "UV coefficient")
    coeff = sy.limit(L*(sy.sqrt(c)/c-1), L, sy.oo)
    require(coeff == sy.Rational(5,33), "relative loss sign")
    return dict(components=n, exact_geometries=5, two=36, signed_three=-72,
                first_relative_loss=str(coeff))


def main():
    rec = [midplane(1.,0.,xi) for xi in (0., 1/6, 1/4)]
    for xi in (0., 0.25):
        rec += [midplane(t,1.,xi) for t in (1.,4.,10.,40.,160.)]
    # At threshold a vanishing s-wave costs two extra powers. Independent
    # asymptotic tests use the scaled kernel, including underflow-sized cases.
    powers = []
    for xi,p in [(0.,3.),(0.25,5.)]:
        ratio = log(two(800.,1.,xi)/two(1600.,1.,xi),2)
        require(abs(ratio-p) < 0.03, "two-body threshold power")
        A = (3/(16*pi**3) if xi == 0 else 15/(64*pi**3))
        require(abs(two(1600.,1.,xi)*1600**p/A - 1) < 0.01, 'leading coefficient')
        powers.append(ratio)
    require(rec[-1]["lower_bound"] > 10 and rec[-1]["lower_bound"] > 3*rec[-2]["lower_bound"],
            "uniform pointwise loss must fail for improvement")
    # Compare the predicted asymptotic lower bounds, including the sharp constant.
    require(0.95 < rec[7]["lower_bound"]/(2*sqrt(2/3)) < 1, "canonical limit")
    require(0.95 < rec[-1]["lower_bound"]/(160*sqrt(2/15)) < 1.05, "improved limit")
    # Evaluate the criterion in a model where K is known analytically.
    k = 2*sqrt(2/3)
    rate = []
    for t in (6.,10.,20.,40.,100.):
        logx = 4*log(t)+0.5*log(two(t,1.,0.))-t
        margin = -log(4*pi*pi*k/3)-logx
        require(margin/t < 1., "spurious bound above the true particle mass")
        rate.append(round(margin/t,9))
    require(rate[-1] > 0.8 and rate[1] > 0, "nonvacuous test")
    require(isclose(two(1.,0.,0.),12/pi**4, rel_tol=1e-12), "canonical massless normalization")
    print(json.dumps(dict(kinematics=exact_group(), maxwell=maxwell(), checks=rec, threshold_powers=powers,
                          canonical_mass_lower_at_6_10_20_40_100=rate),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
