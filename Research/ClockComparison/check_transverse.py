"""Exact local identities in transverse.tex. Requires SymPy.

Free first jets in the transformed graphs and algebraic curvature jets test
the formulas in both time directions. No limit theorem is tested here.
"""
from itertools import product
from random import Random
import sympy as s

rng = Random(6238649)
Q = s.Rational
R = range(4)


def rat():
    return Q(rng.randrange(-7, 8), rng.randrange(1, 8))


def model():
    # e is sqrt(epsilon), not epsilon.
    e = Q(1, rng.randrange(2, 200))
    G = s.Matrix([[2+rat()**2, rat()/10], [0, 3+rat()**2]])
    G[1, 0] = G[0, 1]
    B = s.Matrix([rat(), rat()])
    D = s.Matrix([rat(), rat()])
    a = 1+rat()**2
    h = rat()**2
    q = D.dot(G*D)+1+rat()**2
    return e, G, B, D, a, h, q


def metric(e, G, B, D, a, h, q):
    S = s.Matrix.hstack(e*D, B, s.eye(2))
    g = s.zeros(4)
    g[0, 0], g[0, 1], g[1, 0], g[1, 1] = -e**2*q, -a, -a, h
    return g+S.T*G*S


def check_lapse():
    # Exact differential identity for the change of defining function.
    w, t, L, dw, dt, a, q, h = s.symbols("w t L dw dt a q h")
    old = s.exp(-L*t)*(dw-L*w*dt)
    rhs = -q*old**2-2*a*old*dt+h*dt**2
    x = w*s.exp(-L*t)
    assert s.simplify(s.expand(rhs).coeff(dt, 2) - (h+2*a*L*x-q*L**2*x**2)) == 0
    print("defining function change passed")


def check_flux(e, G, B, D, a, h, q):
    g = metric(e, G, B, D, a, h, q)
    gi = g.inv()
    Delta = a*a+e*e*q*h
    assert g.det() == -Delta*G.det()
    assert gi[0, 0] == -h/Delta and gi[1, 1] == e**2*q/Delta
    assert gi[2:, 0] == (e*h*D+a*B)/Delta
    assert g[0, 0] < 0 and gi[1, 1] > 0
    C = q/(2*a)+1
    ds = s.Matrix([C*e**2, 1, 0, 0])
    assert ds.dot(gi*ds) == e**2*(q-2*C*a-C**2*e**2*h)/Delta < 0
    # Project out the angle to find a timelike direction with decreasing t.
    tp = -e**2*q/(4*a)
    xp = -e*D-B*tp
    v = s.Matrix([1, tp, xp[0], xp[1]])
    if h*tp**2 < e**2*q/2:
        assert v.dot(g*v) < 0 and tp < 0 < ds.dot(v)
    assert ds.dot(s.Matrix([1, 0, 0, 0])) > 0
    Ft = s.Symbol("Ft")
    X = s.Matrix([rat(), rat()])
    d = 1+rat()**2
    n = s.Matrix([1, -Ft, -X[0], -X[1]])
    r = 1+e*D.dot(X)
    z = Ft-B.dot(X)
    quad = (e**2*q*z**2+2*a*e*D.dot(X)*z+Delta*(X.dot(G.inv()*X)+d*d))/(2*a)
    defect = n.dot(gi*n)+d*d
    assert s.expand(defect*Delta-2*a*(Ft+quad-h*r**2/(2*a)-B.dot(X))) == 0
    # Fluxes in units m/sqrt(Delta)
    T = a*r+e**2*q*z
    W = h*r-a*z
    V = Delta*G.inv()*X-B*T-e*D*W
    Vd = Delta*d
    assert (s.Matrix([W, T, V[0], V[1]])+Delta*gi*n).applyfunc(s.expand) == s.zeros(4, 1)
    assert s.expand(T*Ft+V.dot(X)+Vd*d-W-Delta*defect) == 0
    # Positivity of the energy in (e*Ft, d_X F, d_distance F)
    p = s.Matrix([a*D[0], a*D[1], 0])
    block = Delta*s.diag(G.inv(), 1)
    form = s.Matrix.vstack(s.Matrix([[q]]).row_join(p.T), p.row_join(block))
    assert all(form[:j, :j].det() > 0 for j in range(1, 5))


def check_curvature(g):
    gi = g.inv()

    def sym():
        T = s.Matrix(4, 4, lambda i, j: rat())
        return T+T.T

    u, v = sym(), sym()

    def kn(U, V, i, j, k, l):
        return U[i, k]*V[j, l]-U[i, l]*V[j, k]-U[j, k]*V[i, l]+U[j, l]*V[i, k]

    ric = s.Matrix(4, 4, lambda j, l:
                   sum(gi[i, k]*kn(u, v, i, j, k, l) for i, k in product(R, repeat=2)))
    scal = (gi*ric).trace()

    def weyl(i, j, k, l):
        return (kn(u, v, i, j, k, l)-kn(g, ric, i, j, k, l)/2+
                scal*kn(g, g, i, j, k, l)/12)

    pairs = [(i, j) for i, j in product(R, repeat=2) if i < j]

    def blade(i, j):
        return gi[2, i]*gi[3, j]-gi[2, j]*gi[3, i]

    upper = sum(blade(i, j)*blade(k, l)*weyl(i, j, k, l)
                for (i, j), (k, l) in product(pairs, repeat=2))
    assert weyl(0, 1, 0, 1) == g.det()*upper


if __name__ == "__main__":
    check_lapse()
    for _ in range(64):
        e, G, B, D, a, h, q = model()
        for sign in [1, -1]:
            args = e, G, sign*B, sign*D, a, h, q
            check_flux(*args)
            check_curvature(metric(*args))
    print("128 rational cases passed for the inverse graph equation, all fluxes,")
    print("temporal tilt, positive time term and double dual of the vacuum curvature")
