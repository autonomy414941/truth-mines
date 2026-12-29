"""Exact off-horizon tests for the time-dependent radial equations, the operator and the examples.

The two-jet construction extends the one in ../Conic/check.py."""
from itertools import product
from random import Random

from sympy import Matrix, Rational, expand, eye, symbols, trace, zeros

rng = Random(374912)
half = Rational(1, 2)


def check(expr, label):
    if isinstance(expr, Matrix):
        for k, term in enumerate(expr):
            check(term, (label, k))
    elif expand(expr) != 0:
        raise AssertionError((label, expand(expr)))


def sym(x):
    return half*(x+x.T)


def ricci(g, dg, ddg):
    """Metric two-jet to Ricci by the full lower Riemann tensor."""
    inv = g.inv()
    ids = range(g.rows)

    def first(i, j):
        return half*Matrix([dg[i][j, k]+dg[j][i, k]-dg[k][i, j] for k in ids])

    G = {(i, j): first(i, j) for i, j in product(ids, repeat=2)}
    U = {p: inv*v for p, v in G.items()}

    def R(i, j, k, t):
        return (half*(ddg[j, k][i, t]+ddg[i, t][j, k]
                      -ddg[i, k][j, t]-ddg[j, t][i, k])
                +G[i, t].dot(U[j, k])-G[i, k].dot(U[j, t]))

    return Matrix(g.rows, g.rows, lambda j, t: sum(
        inv[i, k]*R(i, j, k, t) for i, k in product(ids, repeat=2) if inv[i, k]))


def trial(n, r):
    ids = range(n)
    full = range(n+2)
    pairs = [(i, k) for i, k in product(ids, repeat=2) if i <= k]

    def rand():
        return rng.randint(-4, 4)

    def mat():
        return Matrix(n, n, lambda i, k: rand())

    def vec():
        return Matrix([rand() for _ in ids])

    def block(f, v, a):
        m = zeros(n+2)
        m[0, 0] = f
        m[0, 2:], m[2:, 0], m[2:, 2:] = v.T, v, a
        return m

    # Angular coordinates with vanishing first angular derivatives of gamma
    # at this single point. E = r*d/dr, A = E(gamma)/2.
    A, EA, DA = sym(mat()), sym(mat()), [sym(mat()) for _ in ids]
    M = {(i, k): sym(mat()) for i, k in pairs}
    M.update({(k, i): m for (i, k), m in M.items()})
    h, Eh, EEh, Dh, DEh = vec(), vec(), vec(), mat(), mat()
    f, Ef, EEf, Df, DEf = rand(), rand(), rand(), vec(), vec()
    g = block(r**2*f, r*h, eye(n))
    g[0, 1] = g[1, 0] = 1
    dg = [zeros(n+2), block(r*(2*f+Ef), h+Eh, 2*A/r)]
    dg += [block(r**2*Df[i], r*Dh[i, :].T, zeros(n)) for i in ids]
    ddg = {(i, j): zeros(n+2) for i, j in product(full, repeat=2)}
    ddg[1, 1] = block(2*f+3*Ef+EEf, (Eh+EEh)/r, 2*(EA-A)/r**2)
    for i in ids:
        ddg[1, i+2] = ddg[i+2, 1] = block(
            r*(2*Df[i]+DEf[i]), (Dh+DEh)[i, :].T, 2*DA[i]/r)
    for i, k in pairs:
        ddg[i+2, k+2] = ddg[k+2, i+2] = block(r**2*rand(), r*vec(), M[i, k])
    # New terms. B = d_u(gamma)/(2r), L = d_u d_r(gamma)/2.
    B, L = sym(mat()), sym(mat())
    dg[0] = block(rand(), vec(), 2*r*B)
    for k in full:
        ddg[0, k] = ddg[k, 0] = block(rand(), vec(), 2*L if k == 1 else sym(mat()))
    R = ricci(g, dg, ddg)
    RM = ricci(eye(n), [zeros(n) for i in ids], M)

    theta = trace(A)
    Etheta = trace(EA-2*A*A)
    dtheta = Matrix([trace(DA[i]) for i in ids])
    divA = Matrix([sum(DA[i][i, k] for i in ids) for k in ids])
    Q = h.dot(h)-f
    EH = Eh-2*A*h  # E of raised h
    EQ = EH.dot(h)+h.dot(Eh)-Ef
    p = h+Eh-2*A*h
    Ep = Eh+EEh-2*EA*h-2*A*EH
    J = 2*f+Ef-h.dot(h+Eh)
    EJ = 2*Ef+EEf-EH.dot(h+Eh)-h.dot(Eh+EEh)
    Econn_h = Matrix(n, n, lambda i, k: sum(
        (DA[i][k, a]+DA[k][i, a]-DA[a][i, k])*h[a] for a in ids))
    G = sym(Dh)-Q*A
    EG = sym(DEh)-Econn_h-EQ*A-Q*EA
    div_hA = trace(Dh)*A+sum((h[i]*DA[i] for i in ids), zeros(n))
    angular = (RM+(1+theta)*G+EG+div_hA-half*p*p.T
               -2*sym(Dh.T*A)+2*Q*A*A)

    check(r**2*R[1, 1]+Etheta-theta+trace(A*A), "rr")
    check(2*r*R[1, 2:].T-(Ep+theta*p+2*divA-2*dtheta), "ra")
    check(2*R[0, 1]-((1+theta)*J+EJ+trace(Dh+DEh)
          -2*trace(L)+2*trace(A*B)), "ru")
    check(R[2:, 2:]-angular+2*L+theta*B+trace(B)*A-2*(A*B+B*A), "ab")


def normal_operator():
    E, Z, D, H, c = symbols("E Z D H c")
    check((-E*(E+1)+(2*E+1)*Z+2*H/c).subs(E, -D-half)
          - (-(D+Z)**2+Z**2+2*H/c+half**2), "half density")
    check(2*H*(-D-half)+2*H*D+H, "singular half density")
    # Noncommutative commutator on a test jet; R differentiates scalar l.
    from sympy import Function, diff
    s = symbols("s")
    v, l = Function("v")(s), Function("l")(s)

    def L(u):
        return -diff(u, s, 2)-l**2*u

    def B(u):
        return 2*l*diff(u, s)+diff(l, s)*u

    check(L(B(v))-B(L(v))+4*diff(diff(l, s)*diff(v, s), s)
          -(4*l**2*diff(l, s)-diff(l, s, 3))*v, "commutator")



def angular():
    # Moving coefficients on a cut, K = d_phi, S = d_psi.
    # Frequencies (u,m,r*h), with h the frequency of r^{-1} S.
    from sympy import diff
    x, u, m, h, r = symbols("x u m h r")
    xi = Matrix([u, m, r*h])
    a = Matrix([[2+x*x, x, 1], [x, 3+x, x*x], [1, x*x, 4]])
    b = Matrix([[1-x, 2, x], [2, x**2, 2-x], [x, 2-x, 1+x]])
    w = Matrix([1+x*x, x, 1-2*x])
    p = x**3-1
    Y = m+r*w.dot(xi)+(1+r*p)*h
    q = xi.dot((a+r*b)*xi)-Y**2
    # Lie derivative in angular variables, plus d_s at fixed covector.
    C = (r*w[0]*diff(q, x)-diff(Y, x)*diff(q, u)
         +h*diff(q, h)-r*diff(q, r))
    xi0 = xi.subs(r, 0)
    A0 = xi0.dot(a*xi0)
    q1 = xi0.dot(b*xi0)-2*m*w.dot(xi0)
    lie = w[0]*diff(A0, x)-diff(w.dot(xi0), x)*diff(A0, u)
    check((q-C).subs(r, 0)-A0+m**2-h**2, "periodic leading")
    check(diff(q-C, r).subs({h: 0, r: 0})-2*q1+lie, "periodic correction")
    check(-diff(C, r).subs({h: 0, r: 0})-q1+lie, "invariant correction")


def string():
    from sympy import cancel, diff, sqrt
    R, x = symbols("R x")
    sigma, t = R**2+x, 1-x
    g = Matrix([[-1+2*R/sigma, -2*R*t/sigma, 0],
                [-2*R*t/sigma, t*(R**2+1+2*R*t/sigma), 0],
                [0, 0, 1]])
    T, S = Matrix([1, 0, 1/sqrt(3)]), Matrix([0, -half, 1/sqrt(3)])
    U = T-S
    c = Matrix.hstack(T, S)
    gram = cancel((c.T*g*c).det()/(R-1)**2)
    check(cancel(gram-(R**2*(x-1)+R*(1-x)+x**2-3*x)/(6*sigma)), "Gram")
    check(cancel(gram.subs(R, 1)-x*(x-3)/(6*(1+x))), "limit")
    check(diff(gram, R).subs({R: 1, x: 0})+Rational(1, 6), "opening")
    # Ingoing coordinates. At R=1, pairing with 2U/Sigma equals dR.
    for component in ((g*U).subs(R, 1)):
        check(cancel(component), "generator")
    check(cancel(2*Matrix([1, -t, 0]).dot(U)/(1+x)-1), "ingoing normal")


if __name__ == "__main__":
    angular()
    string()
    normal_operator()
    for dim in (2, 3, 4):
        for radius in (Rational(2, 3), Rational(-3, 4), Rational(1, 7)):
            trial(dim, radius)
    print("Nine time-dependent off-horizon Ricci jets, half-density, angular forms, commutator, and string passed.")
