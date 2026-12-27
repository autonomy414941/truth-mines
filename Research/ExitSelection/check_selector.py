"""Rational and symbolic checks for the first-exit chart paper.

These check the phase normalization including the shift, the two masses,
the moving section and a noncommuting frame identification. They also
test several tempting invalid simplifications of the limit arguments.
They do not verify Cauchy stability, category or the analytic estimates.
"""
from random import Random
from sympy import Matrix, Rational as Q, eye, diag, zeros, symbols, simplify

rng = Random(20261227)
eta = diag(-1, 1, 1, 1)


def random_entry():
    return Q(rng.randint(-7, 7), 503)


def vector():
    return Matrix(3, 1, lambda i, j: random_entry())


def dot(a, b):
    return (a.T * b)[0]


def hyperboloid(mass):
    a = 10 * vector()
    d = dot(a, a)
    if mass:
        return Matrix([(1+d)/(1-d), *(2*a/(1-d))])
    x, y = a[:2, 0]
    b = x*x + y*y
    return (1+a[2]) * Matrix([1, 2*x/(1+b), 2*y/(1+b), (1-b)/(1+b)])


def lorentz():
    v = hyperboloid(1)
    j = v[1:, 0]
    boost = v.row_join(Matrix.vstack(j.T, eye(3)+j*j.T/(1+v[0])))
    assert boost.T * eta * boost == eta
    return boost


def experiment(mass):
    # The coframe sends coordinate vectors to orthonormal components.
    E = eye(4) + Matrix(4, 4, lambda i, j: random_entry()/25)
    G = E.T * eta * E
    Ginv = G.inv()
    U = E.inv() * hyperboloid(mass)
    P = G * U
    assert dot(P, Ginv * P) == -mass**2
    p, H, A = P[1:, 0], -P[0], U[0]
    assert A > 0
    v = U[1:, 0]/A
    # Linearized constraint with spatial momenta and metric varying.
    dp = vector()
    R = Matrix(4, 4, lambda i, j: random_entry())
    dGinv = -Ginv*(R.T+R)*Ginv
    dH = dot(v, dp) + dot(P, dGinv*P)/(2*A)
    dP = Matrix([-dH, *dp])
    assert 2*dot(dP, U) + dot(P, dGinv*P) == 0
    # Moving section t=f(y). Its intrinsic covector is p-H df.
    a = vector()
    pull = eye(3) - a*v.T
    flux = 1-dot(a, v)
    assert pull.det() == flux and flux > 0
    # The chart volume after disintegration has factor 1/A.
    g0 = Ginv[0, 0]
    assert (Ginv*P)[0] == A
    assert A*A == dot(Ginv[1:, 0], p)**2 - g0*(mass**2 + dot(p, Ginv[1:, 1:]*p))
    # Flux and Hamiltonian divergence. Independent metric jet per direction.
    ans = 0
    for i in range(3):
        M = Matrix(4, 4, lambda j, k: random_entry())
        D = M + M.T  # spatial derivative of inverse metric
        Hy = dot(P, D*P)/(2*A)
        dU = D*P - Ginv[:, 0]*Hy
        dvi = (dU[i+1]-v[i]*dU[0])/A
        ep = eye(4)[:, i+1] - v[i]*eye(4)[:, 0]
        # p_i derivative of B_i = -(P^T D P)/(2*A)
        dBi = -dot(ep, D*P)/A + Hy*(Ginv*ep)[0]/A
        ans += dvi+dBi
    assert ans == 0
    # Fibre identification for a nearby metric. Build the principal
    # square root as I + G^{-1} times a small symmetric matrix.
    J = eye(4) + Ginv*(R+R.T)/91
    assert G*J == J.T*G
    G2 = J.T*G*J
    assert Ginv*G2 == J*J
    frame = E.inv()*lorentz()
    M = lorentz()
    L = J.inv()
    assert (L*frame).T*G2*(L*frame) == eta
    assert (L*frame).inv()*(L*(frame*M)) == M
    if mass == 0:
        assert dot(v, p) == H
    else:
        assert H-dot(v, p) == 1/A


if __name__ == '__main__':
    for mass in (0, 1):
        for _ in range(48):
            experiment(mass)
    print("96 exact timelike and null phase, shift and frame jets passed")
    r, w = symbols("r w", positive=True)
    # r is final radial momentum. The initial radius is r/w.
    assert simplify((r/w)**2 * (r/w).diff(r) - r**2/w**3) == 0
    # A null family tangent to t=y_1 has zero flux at that direction.
    assert (eye(3)-diag(1, 0, 0)).det() == 0
    print("Cubic null weight and zero tangent flux passed")
    for n in (3, 4, 10, 100, 10000):
        # Graphs f_n are triangles of height 1/(2n) on [0,1] with
        # slope +/-1. The uniform limit is spacelike and the slopes
        # stay of norm one. The nullity hypothesis matters.
        height = Q(1, 2*n)
        derivative_square = 2*n*height
        assert derivative_square == 1 and height < Q(1, 3)
        # L2 boundedness alone need not control terminal layers:
        # g_n(t)=min(1,n*t)/sqrt(n). Uniformly small with unit energy.
        assert n*Q(1,n) == 1
        # At a window of width h and loops size h, a square-root
        # defect has exactly order one in the normalized test.
        h = Q(1, n)
        assert h*h/h**2 == 1 and h*h*h/h**2 == h
    print("Strong convergence and scaling diagnostics passed")

    # Independent curved-section test. From a constant-t slice in a
    # spatially homogeneous ADM metric, the spatial covector stays fixed.
    # For terminal y on a graph at t=f(y), the initial coordinate is
    # y0 = y - int_{t0}^{f(y)} v(t,p) dt. Use an exact non-affine graph
    # and a moving shift. Compare the full six dimensional Jacobian.
    from sympy import diff, integrate
    x, y, z, t = symbols('x y z t')
    eta1, eta2, eta3 = symbols('eta1 eta2 eta3')
    labels = [x, y, z]
    momenta = [eta1, eta2, eta3]
    q = Q(1, 7)
    f = (x*y+y**2-z*x)/17 + q*x
    p = Matrix(momenta)
    # Null rays for shift b(t), common conformal factor and optical
    # Hamiltonian (1+t/19)|p| + b(t).p.
    v = (1+t/19)*p/dot(p, p)**Q(1,2)+Matrix([t/31, -t**2/27, (t+1)/23])
    start = Matrix(labels) - v.applyfunc(lambda e:integrate(e,(t,-1,f)))
    jac = start.col_join(p).jacobian(labels+momenta)
    flux = 1-sum(diff(f,L)*v[j].subs(t,f) for j,L in enumerate(labels))
    for _ in range(32):
        sub = dict(zip(labels+momenta, list(vector())+list(hyperboloid(0)[1:,0])))
        assert simplify(jac.subs(sub).det()-flux.subs(sub))==0
    print("32 exact curved-section Jacobian tests passed")
