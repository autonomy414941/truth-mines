"""Independent checks for the celestial-direction estimate.

The optical frame tests use exact rational null data. In a target tetrad
the incoming spatial direction is the north pole, with a sphere frame
parallel at that point. No symmetry of the outgoing direction, angular
metric or connection errors is imposed.
"""
import random
import sympy as s

seed = random.Random(629716)


def q(n=5):
    return s.Rational(seed.randrange(-n, n+1), seed.randrange(1, n+1))


def sym():
    b = q()
    return s.Matrix([[q(), b], [b, q()]])


I = s.diag(-1, 1, 1, 1)
N0 = s.Matrix([1, 0, 0, 1])


def connection():
    a = s.Matrix(4, 4, lambda i, k: q(3))
    return I * (a-a.T)


def null_data(h, j):
    k = (1+j.dot(j))/(2*h)
    return s.Matrix([k, j[0]/h, j[1]/h, k-1/h]), h*N0


def ang_deriv(h, L, N, e, H, K, zeta, A):
    # e has columns [e_i]. H,K have their final index raised.
    dj, dlogh, dm = [], [], []
    for i in range(2):
        dL = e*H[i, :].T + zeta[i]*L - A[i]*L
        dN = e*K[i, :].T - zeta[i]*N - A[i]*N
        assert s.expand((dL.T*I*L)[0]) == s.expand((dN.T*I*N)[0]) == 0
        assert s.expand((dL.T*I*N + L.T*I*dN)[0]) == 0
        dlogh.append(dN[0]/h)
        dm.append(dN[1:3, :]/h)
        # dU_A = -(dm)_A (north pole)
        dj.append(dN[0]*L[1:3, :] + h*dL[1:3, :] - h*dm[-1]*L[3])
    return s.Matrix.hstack(*dj).T, s.Matrix(dlogh), s.Matrix.hstack(*dm).T


def test_jets(n):
    for t in range(n):
        E = s.Matrix([[1+abs(q()), q()], [0, 1+abs(q())]])
        g = E*E.T
        H, K = sym()*g.inv(), sym()*g.inv()
        h = (1+abs(q()))**(-1 if t % 3 else 1)
        j = s.Matrix([q(), q()])*2**(t % 12)
        L, N = null_data(h, j)
        e = s.Matrix.vstack(j.T*E.T, E.T, j.T*E.T)
        assert (L.T*I*N)[0] == -1
        assert e.T*I*e == g
        assert e.T*I*L == e.T*I*N == s.zeros(2, 1)
        zeta = s.Matrix([q(31), q(31)])
        Z = s.zeros(2, 2)
        zero_connections = [s.zeros(4), s.zeros(4)]
        principal, dlogh, dm = ang_deriv(h, L, N, e, H, Z, zeta, zero_connections)
        assert dlogh == -zeta and dm.is_zero_matrix
        assert principal == h*H*E
        diff = H.trace()**2 - (H*H).trace()
        assert 2*principal.det() == h**2 * E.det() * diff
        A = [connection(), connection()]
        nu = s.Matrix([q(), q()])
        dj, dlogh, dm = ang_deriv(h, L, N, e, H, K, zeta, A)
        extra, dh0, dm0 = ang_deriv(h, L, N, e, Z, K, s.zeros(2, 1), A)
        assert dj - extra == principal
        assert dm == dm0
        assert dlogh - (nu-zeta) == dh0 - nu
    print(n, "nonround null jets passed with exact rational arithmetic")


def test_degrees():
    R = s.Symbol("R", real=True)
    h = s.Rational(3, 2)
    j = s.Matrix([2*R, -3*R])
    L, N = null_data(h, j)
    e = s.Matrix.vstack(j.T, s.eye(2), j.T)
    # Spin-connection one-form evaluated on the image tetrad.
    basis = [connection() for _ in range(4)]
    def a(v):
        return sum((x*A for x, A in zip(v, basis)), start=s.zeros(4))
    def degree(arr):
        return max(s.degree(s.expand(x), R) for x in arr)
    Z = s.zeros(2, 2)
    dj, dlogh, dm = ang_deriv(h, L, N, e, Z, sym(), s.zeros(2, 1),
                              [a(e[:, i]) for i in range(2)])
    assert degree(dj) <= 2
    assert degree(dm) <= 1 and degree(dlogh) <= 1
    # v transport for a unit lapse
    dN = e*s.Matrix([2, -1]) - a(L)*N
    dL = -a(L)*L
    djv = dN[0]*L[1:3, :] + h*dL[1:3, :] - dN[1:3, :]*L[3]
    assert degree(dN) <= 2
    assert degree(djv) <= 3
    print("r degrees for Dj, Dm, Dh, partial_v N, partial_v j",
          tuple(degree(v) for v in (dj, dm, dlogh, dN, djv)))


def test_primitives():
    x, y = s.symbols("x y", positive=True)
    f = (1+x*x+y*y)**(-4)
    p = (1 - (1+x*x+y*y)**(-3))/(6*(x*x+y*y))
    assert s.cancel(s.diff(x*p, x) + s.diff(y*p, y) - f) == 0
    # A radial test map with both signs of the determinant.
    # Integral on the two sheets of radius 2z/(1+z^2) cancels.
    z = s.Symbol("z", positive=True)
    rho = 2*z/(1+z*z)
    F = (1+rho*rho)**(-4)
    pullback = rho*s.diff(rho, z)*F
    assert s.cancel(pullback.subs(z, 1/z)/z**2 + pullback) == 0
    # Independent exponent balance by rational grid.
    def cost(a):
        return max(s.Rational(1, 2), 2*a, 1-2*a)
    assert min((cost(a), a) for a in [s.Rational(i, 600) for i in range(601)]) == (
        s.Rational(1, 2), s.Rational(1, 4))
    print("Jacobian primitive, orientation cancellation and 1/2 scaling passed")


def test_multiplier():
    # Lie derivative in the untransported coordinate coframe. Treat all
    # functions at an arbitrary point and retain the full shift.
    u, v, x, y = s.symbols("u v x y")
    Z = s.Matrix([u, v, x, y])
    for _ in range(12):
        def field(value):
            return value + sum(q()*z for z in Z)
        a = field(1 + abs(q()))
        b = s.Matrix([field(q()), field(q())])
        e = field(q(2))
        G = s.Matrix([[field(1+e.subs({z: 0 for z in Z})**2), e], [e, field(1)]])
        origin = {z: 0 for z in Z}
        def at(expr):
            return expr.subs(origin)
        def along(expr):
            return at(expr.diff(u) + b[0]*expr.diff(x) + b[1]*expr.diff(y))
        N = s.Matrix([1, 0, b[0], b[1]])
        L = s.Matrix([0, 1/a, 0, 0])
        co = s.Matrix.hstack(-b, s.zeros(2, 1), s.eye(2))
        g = co.T*G*co
        g[0, 1] = g[1, 0] = -a
        X = 2*at(N) + 3*at(L) + s.Matrix([0, 0, q(), q()])
        DN = at(N.jacobian(Z))
        lie = along(g) + at(g)*DN + DN.T*at(g)
        C = at(b.jacobian(s.Matrix([x, y])))
        K = (along(G) + at(G)*C + C.T*at(G))/2
        p = at(co)*X
        rhs = 6*along(a)/at(a) - p.dot(K*p) - 3/at(a)*p.dot(at(G)*b.diff(v))
        assert -X.dot(lie*X)/2 == rhs
    print("relative-speed multiplier passed on 12 exact shifted jets")


if __name__ == "__main__":
    test_jets(48)
    test_degrees()
    test_primitives()
    test_multiplier()
