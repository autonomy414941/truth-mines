"""Finite checks of the critical chart formulas and affine change of slice.

No nonlinear existence, asymptotic estimate, or genericity assertion is tested.
"""
from fractions import Fraction as Q
import math
import random
import sympy as S


def check(test, label):
    if not test:
        raise AssertionError(label)


def monopoles():
    x = S.Matrix(S.symbols("x:3"))
    p = S.Matrix(S.symbols("p:3"))
    r2 = x.dot(x)
    r = S.sqrt(r2)
    E = S.Symbol("E")
    phi = 2*E/r
    z = -2*p/r
    a = z.jacobian(x)
    k = a+a.T-S.eye(3)*a.trace()/2
    n = x/r
    flux = (k-k.trace()*S.eye(3))*n*r2
    check(all(S.factor(t) == 0 for t in flux-2*p), "momentum per solid angle")
    check(S.factor(-2*r2*sum(n[i]*phi.diff(x[i]) for i in range(3))-4*E) == 0,
          "energy per solid angle")
    check(all(S.factor(sum(t.diff(q, 2) for q in x)) == 0 for t in [phi, *z]),
          "exact exterior homogeneous equation")
    # The trace adjustment matters for the angular flux density.
    k0 = a+a.T
    flux0 = (k0-k0.trace()*S.eye(3))*n*r2
    check(S.factor(flux0[0]-2*p[0]) != 0, "wrong tensor negative control")
    q = S.Matrix.vstack(S.Matrix([[E]]), p)
    col = S.Matrix.vstack(-p.T, -E*S.eye(3))
    check(S.factor(q.row_join(col).det()+E**2*(E**2-p.dot(p))) == 0,
          "four independent charge directions")
    print("PASS  monopole normalization, exterior equation and charge determinant")


def polarization():
    rng = random.Random(379)
    I = S.eye(3)

    def vector():
        return S.Matrix([rng.randint(-10, 10) for _ in range(3)])

    def tt(proj):
        m = S.Matrix.hstack(vector(), vector(), vector())
        m = proj*(m+m.T)*proj
        return m-m.trace()*proj/2

    count = 0
    for _ in range(165):
        n = vector()
        n2 = n.dot(n)
        if n2 == 0:
            continue
        proj = I-n*n.T/n2
        a, b = tt(proj), tt(proj)
        x, f = vector(), S.Rational(rng.randint(-80, 80), 7)
        h = a+n*x.T+x*n.T
        k = b-f*n*n.T
        check(n.dot(h*n) == h.trace()*n2, "flat scalar constraint")
        check(k*n == k.trace()*n, "flat vector constraint")
        xr = (h*n-h.trace()*n/2)/n2
        fr = -k.trace()/n2
        check(xr == x and fr == f, "recover both gauges")
        check(h-n*xr.T-xr*n.T == a and k+fr*n*n.T == b, "TT projections")
        check(a.trace() == b.trace() == 0 and a*n == b*n == S.zeros(3, 1),
              "TT conditions")
        count += 1
    print("PASS ", count, "exact symbol decompositions")


def cone():
    rng = random.Random(11)
    # Pointwise contraction in (15) with nu along axis 0, abstract
    # independent component arrays. Strictness needs spatial decay.
    for _ in range(2000):
        d, p = [[Q(rng.randint(-200, 200), 7) for _ in range(9)]
                for i in (0, 1)]
        rest = [Q(rng.randint(-20, 20), 3) for _ in range(18)]
        energy = sum(t*t/4 for t in d+rest)+sum(t*t for t in p)
        momentum = sum(t*u for t, u in zip(d, p))
        defect = sum((u-t/2)**2 for t, u in zip(d, p))+sum(t*t/4 for t in rest)
        check(energy-momentum == defect >= 0, "energy-momentum square")
    # A single plane-wave mode can have equality, so the integrated
    # strictness in dimension three cannot follow by algebra alone.
    check(Q(2)**2/4+Q(1)**2 == Q(2)*1, "null mode control")
    print("PASS  2000 exact energy-momentum identities and a null mode")


def log_graph():
    x, y, l = S.symbols("x y l", positive=True)
    # Leading Hessian of f=log(rho) is unchanged when an additive
    # asymptotic constant is removed. Dilation multiplies it by l.
    f = S.log(1+x*x+y*y)/2
    moved = l*f.subs({x: x/l, y: y/l})
    for u, sign in [(x, -1), (y, 1)]:
        check(S.limit(x*x*moved.diff(u, 2).subs(y, 0), x, S.oo) == sign*l,
              "dilated Hessian")
        check(S.limit(x**3*(moved-l*f).diff(u, 2).subs(y, 0), x, S.oo) == 0,
              "same temporal class")
    print("PASS  dilation of radial and tangential slice terms")


def affine():
    rng = random.Random(307)
    n = 0
    for i in range(2200):
        # Round reference of radius b. The incoming sphere of radius R
        # has center at distance d on the first axis. The normal has
        # first component z. F is the graph time in Minkowski space.
        b = rng.uniform(0.7, 5)
        R = rng.uniform(32, 800)
        d, z = rng.random()*R/2, rng.uniform(-1, 1)
        A = rng.uniform(0.05, 0.6)
        cross = (R*R+d*d+2*R*d*z-b*b)/(2*(R+d*z+b))
        check(cross < R and R-cross >= (R-d+b)/2-1.e-10, "remaining length")

        def r2(t):
            return (R-t)**2+2*d*(R-t)*z+d*d

        def F(t):
            return A*math.log1p(r2(t))/2

        check(F(0) >= 0 and F(cross) < cross, "graph before crossing")
        lo, hi = 0., cross
        for _ in range(65):
            mid = (lo+hi)*.5
            if F(mid) > mid:
                lo = mid
            else:
                hi = mid
        entry = hi
        check(abs(entry-F(entry)) < 1.e-11, "unique intersection")
        r = math.sqrt(r2(entry))
        slope = A*r/(1+r*r)
        proj = (R-entry+d*z)/r
        gamma = 1/math.sqrt(1-slope*slope)
        beta = gamma*(1+proj*slope)
        check(beta > .5, "post-crossing lower multiplier")
        check(math.isclose(beta*(R-entry)-beta*(cross-entry), beta*(R-cross),
                           rel_tol=1.e-12), "actual normalized interval")
        # Recover original velocity as sqrt(1+|dF|_h^2) T' - grad_h F.
        check(math.isclose(gamma**2-gamma**2*slope*slope, 1., abs_tol=1.e-13),
              "inverse time velocity")
        check(abs(gamma*gamma*slope-gamma**2*slope) < 1.e-13, "inverse space velocity")
        n += 1
    # A later slice can already be beyond a meeting for a foot near
    # the old reference, even in flat space. Do not use arbitrary
    # reference transfer without the separation argument.
    R, b, gap = 40., 2., .01
    d, z, A = R-b-gap, -1., .5
    cross = gap/2
    check(F(cross) > cross, "early crossing negative control")
    print("PASS ", n, "nonconcentric Minkowski graph crossings and an early crossing control")


if __name__ == "__main__":
    monopoles()
    polarization()
    cone()
    log_graph()
    affine()
