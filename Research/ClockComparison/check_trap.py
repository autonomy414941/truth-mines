"""Independent algebraic checks of trap.tex (Python 3 and SymPy).

Use non-vacuum metric jets for which Ricci is generally nonzero. Check
the identities before setting these components to zero. Also test a
nonconstant graph in the same four-dimensional jets. No field equation
is used to build a jet. The finite tests supplement the analytic proof.
"""
from functools import lru_cache
from itertools import product
from random import Random
import sympy as sp


def at_origin_functions(q):
    zero = {x: 0 for x in q}

    @lru_cache(maxsize=None)
    def val(f):
        return sp.sympify(f).xreplace(zero)

    @lru_cache(maxsize=None)
    def der(f, i):
        return sp.diff(f, q[i])

    def D(f, *inds):
        for i in inds:
            f = der(f, i)
        return val(f)
    return D


def geometry(g, D, axis):
    """Levi-Civita connection and Ricci, in coordinates, at the origin."""
    n = len(axis)
    I = range(n)
    g0 = g.applyfunc(D)
    gi = g0.inv()
    dg = [g.applyfunc(lambda f: D(f, d)) for d in axis]
    dgi = [-gi*x*gi for x in dg]

    @lru_cache(maxsize=None)
    def low(k, i, j):
        return (dg[i][k, j]+dg[j][k, i]-dg[k][i, j])/2

    @lru_cache(maxsize=None)
    def gradlow(d, k, i, j):
        l = axis[d]
        return (D(g[k, j], l, axis[i])+D(g[k, i], l, axis[j])
                - D(g[i, j], l, axis[k]))/2

    @lru_cache(maxsize=None)
    def con(k, i, j):
        return sum(gi[k, l]*low(l, i, j) for l in I)

    def dc(d, k, i, j):
        return sum(dgi[d][k, l]*low(l, i, j)+gi[k, l]*gradlow(d, l, i, j)
                   for l in I)

    def ric(i, j):
        return (sum(dc(k, k, i, j)-dc(j, k, i, k) for k in I)
                + sum(con(k, i, j)*con(l, k, l)-con(k, i, l)*con(l, j, k)
                      for k, l in product(I, repeat=2)))

    return g0, gi, con, ric


def jet_test(seed):
    rng = Random(seed)
    q = sp.symbols("v dr x y")
    D = at_origin_functions(q)
    I = range(4)
    J = range(2)
    one = sp.S.One
    r0 = sp.Rational(rng.randint(2, 7), 3)
    r = r0+q[1]

    def scalar(c=None, axes=I):
        terms = [one] + [q[k] for k in axes]
        terms.extend(q[i]*q[j] for i in axes for j in axes if i <= j)
        return sum((c if (j == 0 and c is not None)
                    else sp.Rational(rng.randint(-3, 4), 3))*t
                   for j, t in enumerate(terms))

    om, H, a, p = scalar(2), scalar(), scalar(3), scalar()
    W = sp.Matrix([scalar(), scalar()])
    h = sp.Matrix([[a, a*p], [a*p, 1/a+a*p*p]])
    hI = sp.Matrix([[1/a+a*p*p, -a*p], [-a*p, a]])
    g = sp.zeros(4)
    g[2:, 2:] = r*r*h
    g[0, 0] = -H+r*r*W.dot(h*W)
    g[1, 0] = g[0, 1] = om
    g[2:, 0] = r*r*h*W
    g[0, 2:] = g[2:, 0].T
    g0, _, ch, Ric = geometry(g, D, I)
    _, hi, cg, rr = geometry(h, D, (2, 3))
    K = sum(hi[i, j]*rr(i, j) for i, j in product(J, repeat=2))/2
    b = r*om.diff(q[1])/om
    S = (r/2)*hI*h.diff(q[1])
    S0 = S.applyfunc(D)
    shear_b = (S0*S0).trace()/2
    zeta = (sp.Matrix([om.diff(q[2+i]) for i in J])
            + r*r*h*W.diff(q[1]))/(2*om)
    z0 = zeta.applyfunc(D)
    u = H/om**2 - r/om*sum(W[i].diff(q[i+2]) for i in J)
    N = sp.Matrix([2/om, H/om**2, -2*W[0]/om, -2*W[1]/om]).applyfunc(D)
    L = sp.eye(4)[:, 1]
    assert L.dot(g0*N) == 2 and N.dot(g0*N) == 0
    assert D(b) == r0*ch(1, 1, 1)
    assert r0*r0*Ric(1, 1) == 2*(D(b)-shear_b)
    for i in J:
        assert z0[i] == sum((g0*N)[k]*ch(k, 1, 2+i) for k in I)/2
        divS = sum(D(S[j, i], 2+j) for j in J)-sum(
            cg(l, j, i)*S0[j, l] for j, l in product(J, repeat=2))
        assert r0*Ric(1, 2+i) == (r0*D(zeta[i], 1)+2*z0[i]
                                      - D(b, i+2)+divS)
    divz = sum(D((hI*zeta)[i], 2+i) for i in J)
    residual = r0*D(u, 1)+(1+D(b))*D(u)-K+divz+z0.dot(hi*z0)
    assert 2*residual == -sum(hi[i, j]*Ric(i+2, j+2)
                               for i, j in product(J, repeat=2))

    # Compute both graph normals from spacetime Christoffel symbols.
    for f in (sp.S.Zero, scalar(0, (2, 3))):
        df = sp.Matrix([D(f, i+2) for i in J])
        E = sp.eye(4)[:, 2:]+r0*L*df.T
        F = N-2*sp.eye(4)[:, 2:]*hi*df/r0-df.dot(hi*df)*L
        assert F.dot(g0*F) == 0 and E.T*g0*F == sp.zeros(2, 1)

        def expn(X):
            def component(i, j):
                d2R = r0*(D(f, 2+i, 2+j)+df[i]*df[j])
                acc = sp.Matrix([sum(ch(k, m, n)*E[m, i]*E[n, j]
                                     for m, n in product(I, repeat=2))
                                 for k in I])+d2R*L
                return -X.dot(g0*acc)
            return sum(hi[i, j]*component(i, j)
                       for i, j in product(J, repeat=2))/(r0*r0)

        lap = sum((D(hI[i, j], 2+i)+r0*df[i]*D(hI[i, j], 1))*df[j]
                  + hi[i, j]*D(f, i+2, j+2) for i, j in product(J, repeat=2))
        assert r0*expn(-L) == -2
        assert r0*expn(F)/2 == (D(u)-lap-2*z0.dot(hi*df)
                                - D(b)*df.dot(hi*df))
    assert D(b) != shear_b
    print("4D Ricci and graph identities passed, seed", seed)


def constants():
    R = sp.Rational
    w, c, x, y, t = sp.symbols("w c x y t", real=True)
    # Matrix generator rotating on the determinant-one cone.
    T = sp.Matrix([[sp.cos(2*t), sp.sin(2*t)], [sp.sin(2*t), -sp.cos(2*t)]])
    H = sp.sqrt(1+x*x)*sp.eye(2)+x*T
    guess = sp.sqrt(1+x*x)*sp.eye(2)-x*T
    assert sp.trigsimp(H*guess-sp.eye(2)) == sp.zeros(2)
    assert sp.trigsimp(((guess*H.diff(t))**2).trace()/8-x*x) == 0
    # The smallest possible pointwise margin over 2.4w is positive.
    poly = sp.Poly(R(99, 100)*(1-w/100)+R(79, 100)*(1+w+w*w/2)-R(12, 5)*w, w)
    assert poly.discriminant() < 0 and poly.LC() > 0
    d = R(1, 50)
    quo = sp.integrate(1-y*y, (y, d, 1))/sp.integrate((y-d)**2, (y, d, 1))
    assert quo == (2+d)/(1-d)
    cap = (sp.sqrt(R(101, 100)*quo)+R(1, 100))**2
    assert cap < R(212, 100)
    assert (1-d)/2-R(4, 5)/2 > 0
    print("rotating shear identity and exact discriminant passed")
    print("upper Rayleigh ratio", float(cap), "versus lower bound 2.4")


if __name__ == "__main__":
    constants()
    for sample in (11, 31, 61, 97):
        jet_test(sample)
