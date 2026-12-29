"""Slope-free and flux identities for the chiral boundary test.

Exact rational-coordinate jets on a disk. The moving orthonormal
frame is triangular, so its time rotation is generally nonzero.
Only the three optical transport equations are imposed. Geometry,
spin derivatives, the graph metric and its Levi-Civita connection
are computed independently in coordinates. Requires SymPy.
"""
from itertools import product
from random import Random
import sympy as sp


def test(seed):
    rng = Random(seed)
    x, y, t = q = sp.symbols("x y t", real=True)
    origin = {v: 0 for v in q}
    I = range(2)
    i = sp.I

    def field(const=None):
        c = sp.S(const) if const is not None else sp.Rational(rng.randint(-4, 4), 5)
        terms = [x, y, t, x*x, x*y, y*y, x*t, y*t, t*t]
        return c+sum(sp.Rational(rng.randint(-5, 5), 3)*v for v in terms)

    def val(f, *indices):
        for a in indices:
            f = f.diff(q[a])
        return f.xreplace(origin)

    def gradient(f):
        return sp.Matrix([val(f, a) for a in I])

    def matrix(M, *indices):
        return M.applyfunc(lambda f: val(f, *indices))

    def roc(M, g, dg):
        """Connection 1-form <nabla_a e1,e2> of an oriented frame."""
        lo = lambda a, b, c: (dg[a][b, c]+dg[b][a, c]-dg[c][a, b])/2
        # The first column of our frame is always a multiple of
        # the x coordinate vector. Its coefficient derivative
        # contributes zero when paired with the second column.
        return sp.Matrix([sum(M[0, 0]*M[l, 1]*lo(a, 0, l) for l in I) for a in I])

    def magnitude(v):
        return sp.expand(v*sp.conjugate(v))

    def plus(z):
        return z[0]+i*z[1]

    def minus(z):
        return z[0]-i*z[1]

    a, p, u = field(2), field(), field()
    h = sp.Matrix([[a*a, a*a*p], [a*a*p, 1/a**2+a*a*p*p]])
    E = sp.Matrix([[1/a, -a*p], [0, a]])
    zeta = sp.Matrix([field(), field()])
    logj, phase = field(), field()
    z = matrix(zeta)
    g = matrix(h)
    gi = g.inv()
    g1 = [matrix(h, d) for d in range(3)]
    g2 = [[matrix(h, d, e) for e in range(3)] for d in range(3)]
    M = matrix(E)
    assert M.T*g*M == sp.eye(2) and g.det() == 1
    de = [matrix(E, d) for d in range(3)]
    dgi = [-gi*v*gi for v in g1]
    omega = roc(M, g, g1)

    def od(d):
        # First variation of the spin connection, full product rule.
        v = sp.Symbol("v")
        o = roc(M+v*de[d], g, [g1[k]+v*g2[d][k] for k in I])
        return o.diff(v).subs(v, 0)

    K = od(1)[0]-od(0)[1]
    S = gi*g1[2]/2
    b = (S*S).trace()/2
    dS = [(dgi[d]*g1[2]+gi*g2[2][d])/2 for d in I]
    db = sp.Matrix([(S*dS[d]).trace() for d in I])
    Christ = lambda k, m, n: sum(gi[k, l]*(g1[m][l, n]+g1[n][m, l]-g1[l][m, n])/2
                                for l in I)
    divS = sp.Matrix([sum(dS[l][l, m] for l in I)
                      - sum(Christ(k, l, m)*S[l, k] for k, l in product(I, repeat=2))
                      for m in I])
    divz = sum((dgi[k]*z+gi*matrix(zeta, k))[k] for k in I)
    zt = db-divS-2*z
    ut = K-divz-z.dot(gi*z)-(1+b)*val(u)
    # Frame rotation in the time direction, since e1 is axial.
    ang = (M.T*g1[2]*M)[1, 0]/2
    dang = sp.Matrix([((de[d].T*g1[2]*M+M.T*g1[2]*de[d]+M.T*g2[2][d]*M)[1, 0]/2)
                      for d in I])
    ell = gradient(logj)
    chi = gradient(phase)
    P = (ell-z)/2+i*(chi-omega/2)
    Pt = (db-zt)/2+i*(dang-od(2))/2
    A = plus(M.T*P)
    At = plus(de[2].T*P+M.T*Pt)
    deriv = ((1+b)*(magnitude(A)-val(u))
             + 2*sp.re(At*sp.conjugate(A))-ut)
    tw = minus(M.T*(sp.eye(2)-S.T)*P)
    star = sp.Matrix([[0, -1], [1, 0]])*gi
    B = star*(omega-2*chi)
    divflux = divz-K+ell.dot(gi*(z-B))
    assert sp.simplify(deriv-magnitude(tw)-divflux) == 0
    wrong = plus(M.T*(sp.eye(2)-S.T)*P)
    assert sp.simplify(deriv-magnitude(wrong)-divflux) != 0

    # Pull the spinor back to a graph t=f(x,y) with f(0)=0.
    f = field(0)
    df = gradient(f)
    pull = [g1[d]+df[d]*(g1[2]+2*g) for d in I]
    ow = roc(M, g, pull)
    zz = z+(b*sp.eye(2)-S.T)*df
    Pg = (ell+(1+b)*df-zz)/2+i*(chi+ang*df/2-ow/2)
    Ag = plus(M.T*Pg)
    assert sp.expand(Ag-A-plus(M.T*df)) == 0
    # Integrating the graph Laplacian term by parts gives the following.
    gg = df.dot(gi*df)
    corr = (magnitude(Ag)-magnitude(A)-(ell+(1+b)*df).dot(gi*df)
            + 2*z.dot(gi*df)+b*gg)
    assert sp.simplify(corr-(z-B).dot(gi*df)) == 0
    # The derivative of the scalar principal symbol.
    assert ((1+b)*gi+dgi[2]
            == (sp.eye(2)-S)*gi*(sp.eye(2)-S.T))
    print("jet", seed, "affine spin transport, flux, twist sign, graph and symbol passed")


if __name__ == "__main__":
    for sample in (3, 7, 19, 29, 41, 61, 103, 116, 201, 320):
        test(sample)
