"""Jet identities and localization tests for tiltflux.tex."""
import random
import sympy as s

rng = random.Random(629182)

def rand():
    return s.Rational(rng.randint(-5, 5), rng.randint(1, 5))


def mat(n, m):
    return s.Matrix(n, m, lambda _i, _j: rand())


def sym(A):
    return (A+A.T)/2


def check_jet(idx):
    # Give the metric and its ordinary derivatives independently in
    # (u,v,x1,x2), then compute the ambient covariant derivatives.
    E = s.eye(4)
    eu, ev, e = E.col(0), E.col(1), E[:,2:]
    a, b = 1+rand()**2, mat(2, 1)
    O = mat(2,2)
    G = s.eye(2)+O.T*O
    Gi = G.inv()
    B = eu*ev.T+ev*eu.T
    W = e.T-b*eu.T
    g = -a*B+W.T*G*W
    gi = g.inv()
    da, db = mat(4, 1), mat(2,4)
    dG = [sym(mat(2,2)) for i in range(4)]
    dg = [-da[i]*B+W.T*dG[i]*W-2*sym(W.T*G*db.col(i)*eu.T) for i in range(4)]
    gam = [gi*s.Matrix(4,4,lambda l,j:
              (dg[i][l,j]+dg[j][l,i]-dg[l][i,j])/2) for i in range(4)]
    def con(A):
        return sum((A[i]*gam[i] for i in range(4)), start=s.zeros(4))
    N = eu+e*b
    L = ev/a
    H = dG[1]/(2*a)
    K = sum((N[i]*dG[i] for i in range(4)), start=s.zeros(2))/2+sym(G*db*e)
    V = G*db*ev/a
    nu = (V+e.T*da/a)/2
    h = (1+rand()**2)**((idx%7)-3)
    m = 1+rand()**2
    P = 2**(idx%9)*mat(2,1)
    d = Gi*P
    r2 = P.dot(d)
    w = -h*P
    k = (m+w.dot(Gi*w))/(2*h)
    dt = (h-b.dot(w))*eu+a*k*ev+e*w
    dd = sym(mat(4,4))
    assert dt.dot(N) == h and dt.dot(L) == k
    T, n = -gi*dt, N/h
    Z = T-m*n/2
    F = e+N*P.T
    assert Z == h*(L+e*d+r2*N/2)
    assert Z.dot(g*Z) == 0 and n.dot(g*Z) == -1
    assert F.T*dt == F.T*g*Z == F.T*g*n == s.zeros(2,1)
    assert F.T*g*F == G
    def nablaN(X):
        return e*db*X+con(X)*N
    def dh(X):
        return N.dot(dd*X)+dt.dot(e*db*X)
    def nablan(X):
        return nablaN(X)/h-N*(dh(X)/h**2)
    def nablaT(X):
        Gx = sum((X[i]*dg[i] for i in range(4)), start=s.zeros(4))
        return -gi*(dd*X+Gx*T)+con(X)*T
    def nablaZ(X):
        R = nablaT(X)+T.dot(g*nablaT(X))*n-m*nablan(X)/2
        assert Z.dot(g*R) == 0
        return R
    assert F.T*g*nablan(Z) == nu+K*d
    assert dt.dot(nablaN(Z)) == -h**2*(V.dot(d)+d.dot(K*d)-r2*N.dot(da)/(2*a))
    Zmat = s.Matrix.hstack(*(nablaZ(E.col(i)) for i in range(4)))
    Xz = F.T*g*Zmat*F
    assert Xz == Xz.T
    J = Z*Zmat.trace()-Zmat*Z
    assert ev.dot(J) == h/a*(Gi*Xz).trace()
    # Direct covariant projection of D_{F_i} F_j on the cut, using
    # P_i = -e_i(t)/N(t), independently differentiated.
    def dP(X):
        return -(e.T*dd*X+P*dh(X))/h
    def Hess(i, j):
        u, v = F.col(i), F.col(j)
        duv = e*db*u*P[j]+N*dP(u)[j]+con(u)*v
        return dP(u)[j]-d.dot(F.T*g*duv)
    hu = s.Matrix(2, 2, Hess)
    M = -H+sym(P*V.T)+r2*K/2+Xz/h
    A = F.T*da/a
    assert hu == M-sym(P*A.T)
    assert (Gi*hu).trace()+d.dot(A) == (Gi*M).trace()
    assert (r2*(Gi*hu).trace()+2*d.dot(hu*d)+3*r2*d.dot(A)
            == r2*(Gi*M).trace()+2*d.dot(M*d))


def localization():
    # Test the three-quarter gain in transported coordinates for
    # a two-dimensional moving nonorthogonal metric.
    t = s.Symbol('t', positive=True)
    A, F, p, q = (s.Function(u)(t) for u in "AFpq")
    P = s.Matrix([t, t*t-1])
    R = s.Matrix([[2+t, 1], [0, 1]])
    G = R*R.T
    area = 2+t
    Q = P.dot(G.inv()*P)
    W = q**4*A**3*area
    total = (F*W*Q**2).diff(t)/4
    L = W*(F.diff(t)*Q**2 + F*Q*P.diff(t).dot(G.inv()*P))
    rhs = (s.Rational(3,4)*W*F.diff(t)*Q**2-F*W.diff(t)*Q**2/4
           - W*F*Q*P.dot(G.inv().diff(t)*P)/2)
    assert s.cancel(L-total-rhs) == 0
    # Fourier-mode energy and heat extension scale.
    l, s0 = s.symbols("l s0", positive=True)
    assert s.integrate(l**4*s.exp(-2*s0*l**2), (s0,0,s.oo)) == l**2/2
    print("Moving-cut cancellation and heat energy passed")


if __name__ == "__main__":
    for j in range(36):
        check_jet(j)
    print("36 exact spacetime jets, tilt identities, null flux and both divergences passed")
    localization()
