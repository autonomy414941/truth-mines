"""Exact block commutator, inverse evolution, and vacuum data tests."""
from sympy import Function, Matrix, Rational, diag, diff, eye, simplify, symbols, trace


def check(item, label):
    if isinstance(item, Matrix):
        for i, part in enumerate(item):
            check(part, (label, i))
    elif simplify(item) != 0:
        raise AssertionError((label, simplify(item)))


def block_commutator():
    # Two independent y variables, including a mixed term in B.
    r, x, y, lam = symbols("r x y lambda")
    Y = (x, y)

    def coeff(name):
        return Function(name)(r, x, y)

    a, b, d, e, v = map(coeff, ("a", "b", "d", "e", "v"))
    B = Matrix([[b, e], [e, d]])
    l = Function("l")(r)
    p = a*l

    def grad(f):
        return Matrix([diff(f, z) for z in Y])

    def div(vec):
        return sum(diff(vec[i], z) for i, z in enumerate(Y))

    def L(f):
        return diff(a*diff(f, r), r)+div(B*grad(f))+(a*l**2-lam)*f

    def C(f):
        return 2*p*diff(f, r)+diff(p, r)*f

    R = 2*diff(a, r)*p-4*a*diff(p, r)
    S = 2*p*B.diff(r)
    J = -2*B*grad(p)
    U = (diff(a*diff(p, r, 2), r)+div(B*grad(diff(p, r)))
         -2*p*diff(a*l**2, r))
    target = (-diff(R*diff(v, r)+J.dot(grad(v)), r)
              -div(J*diff(v, r)+S*grad(v))+U*v)
    check((L(C(v))-C(L(v))-target).expand(), "symmetric block operator")


def radial_vacuum():
    # Homogeneous five-dimensional metric, helical coframe.
    r = symbols("r", positive=True)
    a, b, c = symbols("a b c")
    U = eye(4)
    U[3, 0] = 2
    P = (Rational(2, 3), Rational(2, 3), Rational(-1, 3), 0)
    h = U.T*diag(-r**(2*P[0]), r**(2*P[1]), r**(2*P[2]), 1)*U
    Q = h.inv()
    K = h.diff(r)/2
    check(-diff(trace(Q*K), r)-trace(Q*K*Q*K), "Kasner normal Ricci")
    check(-K.diff(r)-trace(Q*K)*K+2*K*Q*K, "Kasner angular Ricci")
    k = Matrix([a, b, c, 0])
    q = k.dot(Q*k)
    check(r**Rational(4, 3)*q-(b**2-a**2+r**2*c**2), "normalized symbol")
    check(Q[3, 3]-(1-4/r**Rational(4, 3)), "temporal covector")
    check(h[3, 3]-1, "spacelike translation")
    check((-K.diff(r)+K*Q*K)[1, 1].subs(r, 1)-Rational(2, 9), "nonzero R")
    for sign in (-1, 1):
        ray = Matrix([1, sign, 0, 0])
        check(ray.dot(Q*ray), "persistent null")
        check((K*Q*ray).dot(Q*ray), "tangent geodesic")


def opening():
    q = diag(-1, 1, 1, 1)
    qp = Matrix([[0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 1, 0], [1, 0, 0, -1]])
    # In this frame the extra line is the fourth covector.
    A = -qp*q/2
    check(trace(A), "zero trace")
    check(trace(A*A)-trace(A)**2, "vacuum constraint")
    check(q*A-A.T*q, "self-adjoint shape")
    H1 = 2*q*A
    H2 = 4*q*A*A
    Q1 = -q*H1*q
    Q2 = 2*q*H1*q*H1*q-q*H2*q
    check(Q1-qp, "first inverse derivative")
    K = H1/2
    R = -H2/2+K*q*K
    check(Q2-q*(6*K*q*K+2*R)*q, "second inverse derivative")
    t, x, y = symbols("t x y")
    k = Matrix([t, x, y, 0])
    check(k.dot(Q1*k)-y**2, "first nonnegative")
    check(k.dot(Q2*k)-y**2-t**2, "second strictly opening")


def variable_data():
    # Flat Lorentz face, nonconstant normal form with compact y direction.
    y = symbols("y")
    C = symbols("C", positive=True)
    p = Function("p")(y)
    q, c = C-2*p, 3*p*p/C-2*p
    A = diag(p, p, q, c)
    check(trace(A*A)-trace(A)**2, "Hamiltonian")
    check(diff(c-trace(A), y), "momentum")
    check(2*(p-c)-6*p*(1-p/C), "transverse derivative")


def null_boost():
    u, v, d = symbols("u v d", positive=True)
    q = Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    P = diag(1/d, d, 1)
    k = Matrix([u, v, 0])
    check(P.T*q*P-q, "Lorentz transformation")
    check((P*k).dot(q*P*k)-2*u*v, "invariant")
    a, b, c = symbols("a b c")
    X = Matrix([a, b, c])
    check((P.inv().T*X).dot(P*k)-(a*u+b*v), "transformed linear coefficient")


def patch_identity():
    # Variables in the quotient. Test both signatures at the level
    # of connection products on exact jets, retaining arbitrary Hessians.
    from sympy import zeros
    D = Matrix([1, -2, 3])
    Y = Matrix([[1, 4, 1], [4, 2, -2], [1, -2, 3]])
    dr = Matrix([[2, 3, 3], [3, -1, 1], [3, 1, 0]])
    e = eye(3)
    s, w = Rational(2, 7), Rational(3, 5)
    for metric in (e, diag(-1, 1, 1)):
        H = metric+s**2*D*D.T
        inv = H.inv()
        check(inv*D-metric.inv()*D/(1+s**2*D.dot(metric.inv()*D)), "shift")
        dH = [Y*(i+1)+s*D[i]*dr+s**2*(
            Y[:, i]*D.T+D*Y[:, i].T) for i in range(3)]
        v = -s*w*inv*D
        dv = Matrix.hstack(*[-s*(D[i]*inv*D-w*inv*dH[i]*inv*D+w*inv*Y[:, i])
                             for i in range(3)])
        lie = sum((v[i]*dH[i] for i in range(3)), zeros(3))+dv.T*H+H*dv
        Hconn = Matrix(3, 3, lambda i, k: sum(
            (inv*D)[a]*(dH[i][k, a]+dH[k][i, a]-dH[a][i, k])/2 for a in range(3)))
        check(w*dr+2*s*D*D.T+lie-w*(dr-2*s*(Y-Hconn)), "graph derivative")


if __name__ == "__main__":
    patch_identity()
    block_commutator()
    radial_vacuum()
    opening()
    variable_data()
    null_boost()
    print("Graph derivative, block commutator, Lorentz frame, radial Ricci, and vacuum data checks passed.")
