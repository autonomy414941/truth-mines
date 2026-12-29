"""Symbolic packet identities, principal gauge and a Rosen wave.
Run with Python and SymPy. These are algebra checks, not PDE estimates.
"""
from itertools import product
from sympy import I, Matrix, Rational, diff, exp, simplify, sqrt, symbols, eye, Function


def zero(expr, label):
    if simplify(expr) != 0:
        raise ArithmeticError((label, expr))


def packets():
    n = 4
    u = Matrix(symbols("u:4", real=True))
    xi = Matrix(symbols("xi:4", real=True))
    ell = sqrt(1 + xi.dot(xi))
    t = symbols("t", real=True)
    e = exp(I*u.dot(xi) - t*ell*u.dot(u))
    amp = 1 + I*t*u.dot(xi)/ell
    div = sum(diff(I*u[j]*ell*e, xi[j]) for j in range(n))
    zero((diff(e*amp, t) - div)/e, "synthesis")
    zero((I*u.dot(xi)/ell/2/2 + 1) - amp.subs(t, Rational(1, 4)), "midpoint")
    e = (ell/(2*symbols("pi")))**(n//2) * exp(-I*u.dot(xi)-ell*u.dot(u)/2)
    for j in range(n):
        zero(-diff(e, u[j])/e-I*xi[j]-ell*u[j], "center derivative")
        zero(diff(e, xi[j])/e + I*u[j] -
             diff(ell, xi[j])*(n/(2*ell)-u.dot(u)/2), "frequency derivative")
        for k in range(n):
            form = (-xi[j]*xi[k] + I*ell*(xi[j]*u[k]+xi[k]*u[j])
                    - ell*int(j == k) + ell**2*u[j]*u[k])
            zero(diff(e, u[j], u[k])/e - form, "second derivative")
    print("Synthesis divergence, midpoint and packet derivatives in dimension four")


def covariance():
    lam = symbols("l", positive=True)
    for n in range(1, 7):
        mu = Matrix(symbols(f"m:{n}", positive=True))
        D = lam + sum(mu)
        Q = Matrix.diag(*mu) - mu*mu.T/D
        expected = lam / D
        for m in mu:
            expected *= m
        zero(Q.det(method="domain-ge") - expected, "center determinant")
    print("Center determinants for 1 through 6 donors")


def gauge():
    # All 15 metric Hessian polarizations, tested on a spanning set
    # of symmetric contractions and frequency squares in five dimensions.
    n = 5
    e = [eye(n).col(i) for i in range(n)]
    vecs = [e[i]+e[j] for i in range(n) for j in range(i, n)]
    # Test the matrix identity with symbolic rank-one vectors.
    a = Matrix(symbols("a:5"))
    k = Matrix(symbols("k:5"))
    v = Matrix(symbols("v:5"))
    h, H = a*a.T, v*v.T
    gma = h*H*k - k*(H*h).trace()/2
    for i, j in product(range(n), repeat=2):
        curv = sum(H[c,d]*(k[c]*k[j]*h[i,d]+k[i]*k[d]*h[c,j]
                           - k[c]*k[d]*h[i,j]-k[i]*k[j]*h[c,d])
                   for c, d in product(range(n), repeat=2))
        zero((curv - gma[i]*k[j]-gma[j]*k[i]+k.dot(H*k)*h[i,j]).expand(),
             "curvature gauge")
    cols = [(w*w.T).reshape(25,1) for w in vecs]
    if Matrix.hstack(*cols).rank() != 15:
        raise ArithmeticError("span")
    print("All five-dimensional metric, contraction and Hessian principal polarizations")


def rosen():
    u, v, x, y, z = p = symbols("u v x y z")
    a, b = Function("a")(u), Function("b")(u)
    g = Matrix.diag(0, 0, a*a, b*b, 1)
    g[0,1] = g[1,0] = -1
    h = g.inv()
    D = range(5)
    G = {(i,j,k): simplify(sum(h[i,l]*(diff(g[k,l],p[j])+diff(g[j,l],p[k])
                              -diff(g[j,k],p[l])) for l in D)/2)
         for i,j,k in product(D, repeat=3)}
    def R(i,j,k,l):
        return simplify(diff(G[i,j,l],p[k])-diff(G[i,j,k],p[l])
                        + sum(G[i,m,k]*G[m,j,l]-G[i,m,l]*G[m,j,k] for m in D))
    for j, l in product(D, repeat=2):
        ric = sum(R(i,j,i,l) for i in D)
        rhs = -diff(a,u,2)/a-diff(b,u,2)/b if j == l == 0 else 0
        zero(ric - rhs, "Ricci")
    zero(R(2,0,2,0)+diff(a,u,2)/a, "frame curvature")
    dt = Matrix([1,1,0,0,0])
    T = Matrix([0,1,0,0,1])
    zero(dt.dot(h*dt)+2, "temporal")
    zero(T.dot(g*T)-1, "stationary norm")
    zero(T.dot(g.col(1)), "null momentum")
    print("Full Ricci tensor, frame curvature and zero energy in the Rosen example")


if __name__ == "__main__":
    packets()
    covariance()
    gauge()
    rosen()
