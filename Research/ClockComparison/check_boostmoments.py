"""Check metric jets, timelike chords and sharpness in boostmoments.tex."""
import random
import numpy as np
import sympy as s

rng = random.Random(629183)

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
    K = sum((N[i]*dG[i] for i in range(4)), start=s.zeros(2))/2+sym(G*db*e)
    V = G*db*ev/a
    nu = (V+e.T*da/a)/2
    zeta = nu-e.T*da/a
    assert e*db*N+con(N)*N == N.dot(da)*N/a
    assert e*db*L+con(L)*N == e*Gi*nu
    assert -L*L.dot(da)/a+con(L)*L == s.zeros(4,1)
    assert -L*N.dot(da)/a+con(N)*L == -L*N.dot(da)/a-e*Gi*zeta
    p = mat(2,1)*s.Integer(2)**(idx%10)
    alpha = s.Integer(3)**(idx%19-9)*(1+rand()**2)
    beta = (1+p.dot(G*p))/(2*alpha)
    U = alpha*L+beta*N+e*p
    assert U.dot(g*U) == -1
    D = U.dot(g*(e*db*U+con(U)*N))
    assert D == -N.dot(da)/a*alpha*beta+p.dot(K*p)+alpha*p.dot(V)
    for sign in (1,-1):
        # Derivative at parameter zero of the exponential flow factor.
        c = 1+abs(D)/(alpha*(beta+alpha/a))
        X = sign*(e*db*U+con(U)*N)+c*(U[0]+U[1])*N
        assert U.dot(g*X) < 0
    # Projection factor of the longitudinal cut onto spatial labels.
    M = mat(4,4)
    if M.det():
        assert M[1:,[0,2,3]].det() == -M.det()*M.inv()[1,0]


def rectangles(v):
    if len(v)==1:
        return 1.
    n = len(v)//2
    l, r = v[:n], v[n:]
    return rectangles(l)+rectangles(r)+l.sum()*(1/r).sum()+r.sum()*(1/l).sum()


def intervals():
    rand0 = np.random.default_rng(4213)
    for j in range(500):
        ell = 2.**rand0.uniform(-7,7)
        n = 64
        E = np.exp(rand0.uniform(-12,12,n))
        theta = rand0.uniform(.001,.999)
        B, D = (1/E[:n//2]).mean()*ell, E[n//2:].mean()*ell
        w = np.r_[theta/(2*E[:n//2]), -theta*B*E[n//2:]/(2*D)]
        assert abs(w.sum()) <= 1.e-13*abs(w).sum()
        got = np.sqrt(1-2*w*E).mean()*2*ell
        lower = np.sqrt(1-theta)*ell+np.sqrt(ell**2+theta*B*D)
        assert got >= lower*(1-1.e-13)
        assert np.isclose(rectangles(E),E.sum()*(1/E).sum(),rtol=5.e-13)
        # Angular variance plus scalar product deficit is the chord gap.
        r = E[:,None]
        j = rand0.normal(size=(n,2))*np.exp(rand0.uniform(-3,5))
        beta = (1+(j*j).sum(axis=1))/(2*E)
        A, J = E.sum(), j.sum(axis=0)
        var = ((j-J*r/A)**2/r).sum()
        W = (1/E).sum()
        assert np.isclose(2*A*beta.sum()-J.dot(J),A*(var+W),rtol=1.e-12)
        assert np.isclose(((E-E.mean())**2/E).sum()/A,A*W/n**2-1)
    # The large tilt can coexist with an exact maximizing chord.
    for exponent in range(-20,21):
        r = np.full(128,2.**exponent)
        p = np.full(128,2.**16)
        beta = (1+p**2)/(2*r)
        F = r+beta
        assert np.ptp(F) == 0.
        assert np.all(2*r*beta-p**2 == 1.)
    for theta in (.1,.01,.001,.0001):
        delta = theta**2/100.
        bound = ((2*(1+delta)-np.sqrt(1-theta))**2-1)/theta
        assert 1 < bound < 1+theta


def boosts():
    # The radial argument uses logarithmic derivatives. Only derivatives
    # of exp(lambda B) have to be evaluated at the sampled radius.
    B = np.diag([-1.,1.,0.,0.])
    g = np.eye(4)
    g[:2,:2] = [[0,-1],[-1,0]]
    rng0 = np.random.default_rng(16341)
    for n in range(1,14):
        for phase in np.linspace(0,1,21):
            direction = rng0.normal(size=4)
            direction /= np.linalg.norm(direction)
            D = np.diag(np.exp(np.diag(B)*n*phase))
            t = .5*np.exp(-5*n)*rng0.uniform(-1,1)
            A = D@(np.eye(4)+t*np.outer(B@direction,direction))
            assert abs(np.linalg.det(A)-1-t*direction.dot(B@direction)) < 1.e-12
            inv = np.linalg.inv(A)
            assert np.max(abs(inv.T@g@inv-g)) < 2*np.exp(-3*n)+1.e-12
        assert D[0,0] < 1 and D[1,1] > 1


if __name__ == "__main__":
    for i in range(38):
        check_jet(i)
    print("38 exact null connection, Lie derivative and cut projection jets passed")
    intervals()
    print("500 translated interval and chord checks, extreme tilt tests passed")
    boosts()
    print("273 radial boost Jacobian and target metric checks passed")
