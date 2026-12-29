"""Exact stationary identities, scalar Hessian and the physical pocket."""
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path

from sympy import Matrix, Rational as Q, diag, eye, symbols, zeros

rng = Random(8446)


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def mat(m, n):
    return Matrix(m, n, lambda i, j: rng.randrange(-4, 5))


def sym(n):
    x = mat(n, n)
    return x+x.T


def jet(value, n, draw):
    a = [draw() for i in range(n)]
    b = []
    for i in range(n):
        b.append([b[j][i] if i > j else draw() for j in range(n)])
    return value, a, b


def metric_jet(N, W, H):
    # g = A^t diag(-N^2,H) A. The time derivatives are zero.
    n = H[0].rows
    z = zeros(n+1)
    r = range(n)
    a = eye(n+1)
    a[1:, 0] = W[0]

    def col(w):
        t = z.copy()
        t[1:, 0] = w
        return t

    ai = [col(w) for w in W[1]]
    u = diag(-N[0]**2, H[0])
    ui = [diag(-2*N[0]*N[1][i], H[1][i]) for i in r]
    g = a.T*u*a
    dg = [z]+[v.T*u*a+a.T*b*a+a.T*u*v for v, b in zip(ai, ui)]
    ddg = [[z]*(n+1) for _ in range(n+1)]
    for i, j in product(r, repeat=2):
        a2 = col(W[2][i][j])
        b = diag(-2*(N[1][i]*N[1][j]+N[0]*N[2][i][j]), H[2][i][j])
        d = a2.T*u*a+ai[i].T*ui[j]*a+ai[j].T*ui[i]*a+ai[i].T*u*ai[j]
        ddg[i+1][j+1] = d+d.T+a.T*b*a
    return g, dg, ddg


def ric(g, dg, ddg):
    l = g.inv()
    s = range(g.rows)

    def ch(d, i):
        return Matrix(g.rows, g.rows, lambda a, j:
                      (d[i][a, j]+d[j][a, i]-d[a][i, j])/2)

    c = [l*ch(dg, i) for i in s]
    for i, j in product(s, repeat=2):
        check(c[i][:, j] == c[j][:, i], "torsion")
    v = [[l*(ch(ddg[j], i)-dg[j]*c[i]) for i in s] for j in s]
    out = Matrix(g.rows, g.rows, lambda i, j:
                 sum(v[k][i][k, j]+c[k].trace()*c[i][k, j] for k in s)
                 -v[j][i].trace()-(c[i]*c[j]).trace())
    check(out == out.T, "Ricci symmetry")
    return out, c


def adm(n):
    r = range(n)
    h = sym(n)
    h = h.T*h+eye(n)
    l = h.inv()
    H = jet(h, n, lambda: sym(n))
    N = jet(Q(3, 2), n, lambda: Q(rng.randrange(-5, 5)))
    W = jet(mat(n, 1), n, lambda: mat(n, 1))
    g = metric_jet(N, W, H)
    R, _ = ric(*g)
    er = R-(g[0].inv()*R).trace()*g[0]/2
    rh, c = ric(*H)
    nrm = Matrix([1, *(-W[0])])/N[0]
    check((nrm.T*g[0]*nrm)[0] == -1 and (g[0]*nrm)[1:, 0] == zeros(n, 1),
          "normal")
    check(g[0].inv()[1:, 1:]+(nrm*nrm.T)[1:, 1:] == l, "maximal symbol")
    a = Matrix.hstack(*W[1])
    k = -(sum((W[0][i]*H[1][i] for i in r), zeros(n))+h*a+a.T*h)/(2*N[0])
    tr = (l*k).trace()
    sq = (l*k*l*k).trace()
    dtr = zeros(n, 1)
    div = zeros(n, 1)
    lap = 0
    for i in r:
        b = Matrix.hstack(*W[2][i])
        v = sum((W[1][i][j]*H[1][j]+W[0][j]*H[2][i][j] for j in r), zeros(n))
        q = h*b+H[1][i]*a
        dk = -(v+q+q.T+2*N[1][i]*k)/(2*N[0])
        cov = dk-c[i].T*k-k*c[i]
        dtr[i] = (l*cov).trace()
        div += cov*l[:, i]
        for j in r:
            lap += l[i, j]*(N[2][i][j]-sum(c[i][k, j]*N[1][k] for k in r))
    check(2*(nrm.T*er*nrm)[0] == (l*rh).trace()+tr**2-sq, "Hamiltonian")
    check((er*nrm)[1:, 0] == div-dtr, "momentum")
    check(N[0]*((nrm.T*R*nrm)[0]+sq) == lap+W[0].dot(dtr), "normal Ricci")


def hessian(n):
    # Test the scalar second variation on symbolic entries at a frequency xi.
    q = Matrix(n, n, lambda i, j: symbols("q%d%d" % (min(i, j), max(i, j))))
    x = Matrix(symbols("x0:%d" % n))
    a, t, u = q*x, q.trace(), x.dot(x)
    dr = (u*q+x*x.T*t-x*a.T-a*x.T)/2
    de = dr-eye(n)*(u*t-a.dot(x))/2
    rhs = -u*(q*q).trace()/4+a.dot(a)/2-t*a.dot(x)/2+t*t*u/4
    check((-(q*de).trace()/2-rhs).expand() == 0, "scalar symbol")


def kid(n):
    # Coefficient of delta gamma at data satisfying the two Killing equations.
    # Spatial orthonormal coordinates. Differentiate at fixed k.
    k, ric0 = sym(n), sym(n)
    b, kappa = Q(6, 5), k.trace()
    scal = (k*k).trace()-kappa*kappa
    ric0 += eye(n)*(scal-ric0.trace())/n
    hess = sym(n)
    z = -2*b*k
    lk = -hess+b*(ric0+kappa*k-2*k*k)
    pi = k-kappa*eye(n)
    piZ = lk-z*k-k*z-((lk-z*k).trace())*eye(n)+kappa*z
    for i, j in product(range(n), repeat=2):
        q = zeros(n)
        q[i, j] = q[j, i] = 1
        dpi = -q*k-k*q+(q*k).trace()*eye(n)+kappa*q
        H = hess-hess.trace()*eye(n)-b*ric0+b*(2*k*k-2*kappa*k)
        term = (q*(H+piZ+z.trace()*pi/2)).trace()
        term -= (dpi*z).trace()+q.trace()*(pi*z).trace()/2
        check(term == 0, "metric KID coefficient")


def pocket():
    r = run_path(str(Path(__file__).resolve().parents[1]/"TurningPocket"/"certify.py"))
    x, y, n, l, d, H, G, A, B = [r[k] for k in "x y nu lam d H G A B".split()]
    box = {x: r["ix"], y: r["iy"]}
    check((l, n) == (Q(667, 1000), Q(1, 9)), "reference")
    a, b = Q(8, 15), Q(5, 12)
    c2 = 2*l**2*((1+n)**2-l*l)
    v = ((1-x*x)*y*a/3+(1+y)*(1+l-n+x*x*y*n*(1-l-n)+2*x*n*(1-y))*b/(1-l+n))
    f = G(x)*A(y)+G(y)*B(x)
    fs = G(y)*A(x)+G(x)*B(y)
    j = l*(x-y)*(1-x*x)*(1-y*y)*(1+l*l-n*n+2*(x+y)*l*n-x*y*n*(1-l*l-n*n))/3
    u, t = H(x, y), H(y, x)
    den = d*d*(x-y)**2*t*u
    num = -d*d*(x-y)**2*(t-c2*v)**2+c2*(fs*a*a-2*j*a*b-f*b*b)*u
    for p in -den, num+den/500:
        check(r["certify"](p, box, "timelike") == 49, "coefficient count")
    print("98 positive Bernstein coefficients, norm < -1/500")


if __name__ == "__main__":
    for dim in [2, 3, 4]:
        for sample in range(7):
            adm(dim)
            kid(dim)
        hessian(dim)
    print("21 stationary metric jets, 21 Killing calculations, 3 symbolic Hessians")
    pocket()
