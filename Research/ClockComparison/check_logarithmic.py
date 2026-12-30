"""Parallel frame checks in Minkowski space with two families of cone vertices.

Compare physical connection coefficients differentiated in an inertial
frame with parallelclock, lateframe and logarithmic. Complex step is used
only on explicitly analytic functions. Also test the determinant primitive.
"""
import numpy as np
from fractions import Fraction as Q
from random import Random


rng = Random(7124370)
I = np.eye(2)
J = np.array([[0., -1.], [1., 0.]])
eta = np.diag([-1., 1., 1., 1.])
clock = np.array([1., -.17, .13, .18])
hess = np.array([[.01, .012, .014, .021], [.012, -.03, .024, -.011],
                 [.014, .024, .016, .008], [.021, -.011, .008, .015]])
base = -.125


def tf(A):
    return (A+A.T-np.trace(A)*I)/2


def diff(f, q):
    h = 1.e-20
    return np.array([np.imag(f(q+1j*h*e))/h for e in np.eye(len(q))])


def geo(q, top=False):
    u, v, x, y = q
    if top:
        v = base
    # u is retarded time at the origin, v parametrizes a second
    # timelike observation worldline with variable spatial position.
    C = np.array([.35+.1*v, .15-.2*v, .12+.06*v*v])
    C1 = np.array([.1, -.2, .12*v])
    D = 3.+v+.07*v*v-u
    D1 = 1.+.14*v
    lam = 2/(1+x*x+y*y)
    n = np.array([lam*x, lam*y, lam-1])
    axes = np.array([[1., 0., 0.], [0., 1., 0.]])-np.outer([x,y], n+[0.,0.,1.])
    den = D-C@n
    R = (D*D-C@C)/(2*den)
    a = (D*D1-C@C1-R*(D1-C1@n))/den
    beta = axes@C/den
    return n, axes, R, a, beta, lam


def physical(q):
    u = q[0]
    n, axes, R, a, B, lam = geo(q)
    L = np.r_[1., n]
    screen = np.column_stack([np.zeros(2), axes])
    T0 = .5*np.r_[1., -n]
    getE = lambda V: screen+np.outer(V,L)
    getT = lambda V: T0+V@screen+.5*(V@V)*L
    B0 = geo(q,True)[4]
    return np.vstack([np.r_[u,0.,0.,0.]+R*L, L, getT(B),
                      getE(B), getT(B0), getE(B0)])


def fields(q):
    Y, L, N, E1, E2, T, e1, e2 = physical(q)
    dt = clock+hess@Y
    k = dt@L
    return np.r_[k,[dt@e1/k,dt@e2/k]]


def physical_checks(q):
    n, axes, R, a, B, lam = geo(q)
    vals = physical(q)
    dv = diff(physical,q)
    GI = dv[:,0].T
    conv = np.linalg.inv(GI)
    Y, L, N, E1, E2, T, e1, e2 = vals
    E = vals[3:5]
    e = vals[6:8]
    dt = clock+hess@Y
    X = -eta@dt
    mu = dt@X
    k,p1,p2 = fields(q)
    p = np.array([p1,p2])
    assert k>0 and mu>0
    Z = E@dt/k
    r = B-geo(q,True)[4]
    hit = E-np.outer(Z,L)
    checks = []

    def check(v):
        checks.append(float(np.max(np.abs(v))))

    deriv = lambda D, i: (conv@D)@dv[:,i]
    g = lambda V,W: V@eta@W.T
    check(g(L,T)+1)
    check(g(e,e)-I)
    check(g(E,E)-I)
    check(g(e,L))
    check(g(e,T))
    check(g(N,L)+1)
    check(g(N,N))
    check(g(E,N))
    check(p-Z+r)
    check(dv[1,5:])
    check(GI[:,1]-a*L)
    check(g(GI[:,0],GI[:,1])+a)
    check(g(GI[:,0],GI[:,0])-B@B)
    H = np.array([g(deriv(V,1), E) for V in E])
    K = np.array([g(deriv(V,2), E) for V in E])
    th = np.trace(H)
    xi = np.array([g(deriv(V,1),N) for V in E])
    om = np.array([g(deriv(V,3),E2) for V in E])
    z = J@om-xi
    A = (conv@N)@diff(lambda q: np.log(geo(q)[3]),q)
    alpha = np.array([g(deriv(V,1),T) for V in e])
    P = g(deriv(T,1),T)
    M = np.array([g(deriv(V,5),e) for V in e])
    kt = -hit@hess@hit.T/k-mu*H/(2*k*k)
    D = (hit@conv.T)@diff(fields,q)[:,1:]
    dr = E@conv.T@diff(lambda q:geo(q)[4]-geo(q,True)[4],q)
    check(alpha-xi+H@r)
    check(P-A+2*xi@r-r@H@r)
    check(tf(M)-tf(K-dr-np.outer(z+th*r/2,r)))
    check(tf(D)-tf(M-kt-np.outer(z+th*r+th*p/2,p)))
    dk = diff(fields,q)[:,0]
    check(hit@conv.T@dk/k+xi-H@Z-hit@hess@L/k)
    check(X@conv.T@dk/k**2-(np.trace(D)-P-np.trace(M)
          -(z+th*r)@p-th*(p@p)/2+np.trace(kt)+X@hess@L/k**2))
    rot = np.array([g(deriv(V,6),e2) for V in e])
    check(J@rot-alpha-z-th*r)
    return max(checks), np.linalg.norm(r), np.linalg.norm(D)


def rational():
    value = lambda: Q(rng.randint(-32,32),rng.randint(1,15))
    a,b,c,d = [value() for _ in range(4)]
    D = np.array([[a,b],[c,d]],dtype=object)
    H = np.array([[a,c],[c,d]],dtype=object)
    th = a+d
    one = np.eye(2,dtype=object)
    r,z,xi,r1 = [np.array([value(),value()],dtype=object) for _ in range(4)]
    z1 = (H-th*one)@z+(2*H-th*one)@xi-th*r1
    th1 = -(H@H).trace()
    rhs = (H-th*one)@(z+th*r)+(2*H-th*one)@(xi-H@r)
    assert np.array_equal(z1+th1*r+th*r1,rhs)
    assert (D*D).sum() == (a-d)**2+(b+c)**2+2*(a*d-b*c)
    # exterior derivative of F(y) d arg p for arbitrary radial jets
    x,y,F,F1 = value(),value(),value(),value()
    t = x*x+y*y
    if t:
        w = np.array([x,y],dtype=object)
        om = D@np.array([-y,x])
        dt = 2*(D@w)
        db = (F1/t-F/(t*t))*(dt[0]*om[1]-dt[1]*om[0])+2*(a*d-b*c)*F/t
        assert db == 2*F1*(a*d-b*c)


def band_tests():
    worst = 0.
    for j in range(1,600,7):
        d = 2.**(-j)
        y = np.exp2(np.linspace(-min(2*j,960),2,900))
        w = d/(d+y)
        F = d*np.log1p(y/d)
        # evaluate in dimensionless form, including very small y/d
        r = y/d
        quotient = (np.log1p(r)/(1+j))**2*(1+1/r)
        worst = max(worst,float(np.max(quotient)))
        assert np.all(F<=3*d*(1+j))
        assert np.all((w*y)<=1.001*d)
    assert worst<4
    # late-spike sequences, including a nonsummable pointwise j b_j
    j = np.arange(1,2**17+1)
    cj = j**(-1.12)+np.where((j&(j-1))==0, np.log(1+j)**(-1.3),0.)
    b = np.convolve(cj*cj, np.exp2(-np.arange(450)))[:len(j)]
    av = np.cumsum(j*b)/j
    assert av[-1]<av[2**8-1]
    return worst, av[-1]


if __name__ == "__main__":
    err = []
    for _ in range(128):
        q = np.array([rng.uniform(-.5,.5), rng.uniform(-1.,-.01),
                      rng.uniform(-.8,.8),rng.uniform(-.8,.8)])
        err.append(physical_checks(q))
    worst, translation, derivative = np.max(err,axis=0)
    assert worst<3.e-12 and min(translation, derivative)>1.e-3
    print("128 moving-cone checks",worst,translation,derivative)
    for _ in range(500):
        rational()
    print("500 rational checks for transport and determinant")
    print("radial bound and late-spike test",band_tests())
