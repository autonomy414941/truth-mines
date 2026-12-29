"""Independent pointwise checks of the transverse equation from metric two-jets.

The order j is symbolic. Evaluations of tensor data are exact, with a fixed
seed. The lower Riemann tensor is computed from the full spacetime two-jet.
No field equations or near-horizon isometries are imposed in this test.
"""
from itertools import product
from random import Random

from sympy import Matrix, Rational, Symbol, diff, expand, eye, symbols, trace, zeros

half = Rational(1, 2)
rng = Random(41597)
order = Symbol("j")


def check(expr, label):
    if isinstance(expr, Matrix):
        for k, x in enumerate(expr):
            check(x, (label, k))
    elif expand(expr) != 0:
        raise AssertionError((label, expand(expr)))


def rand():
    return rng.randint(-4, 4)


def sym(m):
    return (m+m.T)*half


def symrand(n):
    return sym(Matrix(n, n, lambda i, j: rand()))


def full_ricci_variation(g, dg, ddg, b, db, ddb):
    """First variation in b. Derivative indices occur first."""
    inv = g.inv()
    dinv = -inv*b*inv
    d = g.rows
    ids = range(d)

    def chris(D):
        return {(i, k): half*Matrix(
            [D[i][k, l]+D[k][i, l]-D[l][i, k] for l in ids])
            for i, k in product(ids, repeat=2)}

    G, dG = chris(dg), chris(db)
    U = {pair: inv*t for pair, t in G.items()}
    dU = {p: inv*dG[p]+dinv*G[p] for p in G}

    def lin(A, i, a, k, t):
        return half*(A[a, k][i, t]+A[i, t][a, k]-A[a, t][i, k]-A[i, k][a, t])

    def riem(i, a, k, t):
        return lin(ddg, i, a, k, t)+G[i, t].dot(U[a, k])-G[i, k].dot(U[a, t])

    def driem(i, a, k, t):
        return (lin(ddb, i, a, k, t)+dG[i, t].dot(U[a, k])
                +G[i, t].dot(dU[a, k])-dG[i, k].dot(U[a, t])
                -G[i, k].dot(dU[a, t]))

    def ricci(a, t):
        pieces = []
        for i, k in product(ids, repeat=2):
            if i == a or k == t:
                continue
            if dinv[i, k] != 0:
                pieces.append(dinv[i, k]*riem(i, a, k, t))
            if inv[i, k] != 0:
                pieces.append(inv[i, k]*driem(i, a, k, t))
        return expand(sum(pieces))

    return ricci


def indicial(n):
    j = order
    ids = range(n)
    full = range(n+2)
    pairs = list(product(ids, repeat=2))
    Id = eye(n)

    def vec():
        return Matrix([rand() for _ in ids])

    def trace_free(A):
        return A-trace(A)*Id/n

    # The section and its first jets in normal coordinates. Its second
    # derivatives are free, including nonzero curvature.
    M = {(i, k): symrand(n) for i, k in pairs if i <= k}
    M.update({(k, i): A for (i, k), A in M.items()})
    h = vec()
    dh = Matrix.vstack(*[vec().T for _ in ids])
    F = rand()
    b = trace_free(symrand(n))
    db = [trace_free(symrand(n)) for _ in ids]
    dd = {}
    for i, k in pairs:
        if i <= k:
            dd[k, i] = dd[i, k] = trace_free(symrand(n))+trace(M[i, k]*b)*Id/n
        check(trace(dd[i, k])-trace(M[i, k]*b), "twice differentiated trace")

    def d_connection(i, a, t, l):
        return half*(M[i, a][t, l]+M[i, t][a, l]-M[i, l][a, t])

    def dd_div(i, a):
        return sum(dd[i, k][k, a] - sum(
            d_connection(i, k, k, l)*b[l, a]+d_connection(i, k, a, l)*b[k, l]
            for l in ids) for k in ids)

    div = Matrix([sum(db[i][i, a] for i in ids) for a in ids])
    ddiv = Matrix(n, n, dd_div)
    d_bh = Matrix.vstack(*[(db[i]*h+b*dh[i, :].T).T for i in ids])
    dric = full_ricci_variation(Id, [zeros(n) for _ in ids], M, b, db, dd)
    lap = Matrix(n, n, dric)-sym(ddiv)
    # Perturb gamma by (j+1)b, so no division is needed in the mixed term.
    w, dw = j*b*h-div, j*d_bh-ddiv
    z = Symbol("z")
    D = h.dot(h)-F
    A = h*div.T-Matrix(n, n, lambda i, k: (db[i]*h)[k])
    drift = sum((h[i]*db[i] for i in ids), zeros(n))
    target = (lap+(j+half)*drift+sym(A)+j*sym((dh-dh.T)*b)
              +j*half*(trace(dh)-(j+1)*D)*b)

    def block(f, v, t):
        Q = zeros(n+2)
        Q[0, 0], Q[0, 2:], Q[2:, 0], Q[2:, 2:] = f, v.T, v, t
        return Q

    # Spacetime two-jet at r=1 in order (u,r,angles).
    g = block(F, h, Id)
    g[0, 1] = g[1, 0] = 1
    dg = [zeros(n+2), block(2*F, h, zeros(n))]
    df = vec()
    dg.extend(block(df[i], dh[i, :].T, zeros(n)) for i in ids)
    d2g = {(i, k): zeros(n+2) for i, k in product(full, repeat=2)}
    d2g[1, 1] = block(2*F, zeros(n, 1), zeros(n))
    B = block(z, w, (j+1)*b)
    dB = [zeros(n+2), block((j+2)*z, (j+1)*w, j*(j+1)*b)]
    dz = vec()
    dB.extend(block(dz[i], dw[i, :].T, (j+1)*db[i]) for i in ids)
    d2B = {(i, k): zeros(n+2) for i, k in product(full, repeat=2)}
    d2B[1, 1] = block((j+2)*(j+1)*z, j*(j+1)*w, (j-1)*j*(j+1)*b)
    for i in ids:
        d2g[1, i+2] = d2g[i+2, 1] = block(2*df[i], dh[i, :].T, zeros(n))
        d2B[1, i+2] = d2B[i+2, 1] = block(
            (j+2)*dz[i], (j+1)*dw[i, :].T, j*(j+1)*db[i])
    for i, k in pairs:
        if i <= k:
            d2g[i+2, k+2] = d2g[k+2, i+2] = block(rand(), vec(), M[i, k])
            d2B[i+2, k+2] = d2B[k+2, i+2] = block(rand(), vec(), (j+1)*dd[i, k])
    ric = full_ricci_variation(g, dg, d2g, B, dB, d2B)
    check(ric(1, 1), "rr")
    check(2*diff(ric(1, 0), z)-(j+1)*(j+2), "ru")
    for i in ids:
        check(ric(1, i+2), "ra")
    for a, t in pairs:
        check(ric(a+2, t+2)-(j+1)*target[a, t], "ab")
    check(trace(target), "trace")


def conjugation():
    j = order
    c, G, P, p2, f, dk, wedge = symbols("c G div_p p2 Lambda dk wedge")
    # <h,p>=-|p|^2, div h=-div p, |h|^2-F=|p|^2+c/G.
    v = G*(half*j*(P-j*p2)+(j+half)*j*p2+half*j*(-P-(j+1)*(p2+c/G)))
    check(v+half*c*j*(j+1), "scalar correction")
    check(j-(j+half)+half, "gradient correction")
    check(j*wedge+j*(dk-wedge)-(j+half)*dk+half*dk, "two-form action")
    # Trace-free first order formula after imposing the horizon F equation.
    h2, divh = symbols("h2 divh")
    Q = h2-(half*h2-half*divh+f)
    check(-f+half*(divh-2*Q)+half*h2, "Li-Lucietti first-order scalar term")


if __name__ == "__main__":
    conjugation()
    for dimension in (2, 3, 3, 4):
        indicial(dimension)
    print("Full Ricci variation at symbolic order, trace, and conjugation checks passed.")
