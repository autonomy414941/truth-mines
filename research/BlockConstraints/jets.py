"""Independent Ricci checks for arbitrary base metric and general fiber variation."""
from itertools import product
from random import Random
from sympy import Matrix, Rational, diag, eye, zeros


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def ric(g, dg, ddg, b, db, ddb):
    """Full coordinate Ricci tensor and its first variation."""
    s = range(g.rows)
    l = g.inv()
    dl = -l*b*l

    def lowered(d):
        return [Matrix(g.rows, g.rows, lambda k, j: Rational(1, 2) *
                       (d[i][k, j]+d[j][k, i]-d[k][i, j]))
                for i in s]

    c, dc = lowered(dg), lowered(db)
    u = [l*a for a in c]
    du = [dl*c[i]+l*dc[i] for i in s]
    v, dv = [], []
    for i in s:
        cx, dcx = lowered(ddg[i]), lowered(ddb[i])
        v.append([l*(cx[j]-dg[i]*u[j]) for j in s])
        dv.append([dl*(cx[j]-dg[i]*u[j])+l*(dcx[j]-db[i]*u[j]-dg[i]*du[j])
                   for j in s])
    r, dr = zeros(g.rows), zeros(g.rows)
    for i, j, k in product(s, repeat=3):
        r[i, j] += v[k][i][k, j]-v[j][i][k, k]+u[k].trace()*u[i][k, j]
        dr[i, j] += (dv[k][i][k, j]-dv[j][i][k, k]+du[k].trace()*u[i][k, j]
                     + u[k].trace()*du[i][k, j])
    for i, j in product(s, repeat=2):
        r[i, j] -= (u[i]*u[j]).trace()
        dr[i, j] -= (du[i]*u[j]+u[i]*du[j]).trace()
    require(r == r.T and dr == dr.T, "Ricci symmetry")
    return r, dr, u


def run():
    rng = Random(890511)

    def sym(n=3):
        u = Matrix(n, n, lambda i, j: rng.randrange(-4, 5))
        return u+u.T

    def signature(s):
        t = sym(len(s))+eye(len(s))
        while t.det() == 0:
            t = sym(len(s))+eye(len(s))
        return t.T*diag(*s)*t

    def two(n):
        a, b, c = sym(n), sym(n), sym(n)
        return [[a, b], [b, c]]

    # General 2-fiber, 3-base, including fiber derivatives in both directions.
    for trial in range(12):
        h, g = signature([1, 1, 1]), signature([-1, 1])
        dh = [sym() for _ in range(3)]+[zeros(3), zeros(3)]
        dg = [sym(2) for _ in range(5)]
        dhh, dgg = [], []
        for i in range(5):
            dhh.append([dhh[j][i] if j < i else (sym() if j < 3 else zeros(3))
                        for j in range(5)])
            dgg.append([dgg[j][i] if j < i else sym(2) for j in range(5)])
        m = range(5)
        r, _, u = ric(diag(h, g), [diag(a, c) for a, c in zip(dh, dg)],
                      [[diag(dhh[i][j], dgg[i][j]) for j in m] for i in m],
                      zeros(5), [zeros(5)]*5, [[zeros(5)]*5]*5)
        rh = ric(h, dh[:3], dhh[:3], zeros(3), [zeros(3)]*3, [[zeros(3)]*3]*3)[0]
        l, q = g.inv(), h.inv()
        lap, low = zeros(2), zeros(2)
        trace = 2*(q*(rh-r[:3, :3])).trace()
        for i, j in product(range(3), repeat=2):
            lap += q[i, j]*(dgg[i][j]-sum((u[i][k, j]*dg[k] for k in range(3)), zeros(2)))
            low += q[i, j]*(dg[i]*l*dg[j]-(l*dg[i]).trace()*dg[j]/2)
            trace += q[i, j]*(l*dg[i]*l*dg[j]).trace()/2
        require((l*lap).trace() == trace, ("volume trace", trial))
        c = 2*r[3:, 3:]+lap-low
        require(c == (l*c).trace()*g/2, ("intrinsic trace free", trial))
    print("12 general 2-dimensional fiber tests")

    counts = [0, 0, 0]
    for trial in range(24):
        p = Matrix([0, 1, (trial % 5)-2])
        h = signature([1, 1])
        g = signature([-1, 1, 1])
        if trial < 6:
            g = diag(1, 1, -1)
            p = Matrix([0, 1, trial % 3])
        dh, dhh = [sym(2), sym(2)], two(2)
        dg, dgg = [sym(), sym()], two(3)
        b, db, dbb = sym(), [sym(), sym()], two(3)
        for i in range(3):
            dg.append(zeros(3))
            dh.append(zeros(2))
            db.append(p[i]*b)
        for i in range(5):
            if i >= 2:
                dgg.append([])
                dhh.append([])
                dbb.append([])
            for j in range(2 if i < 2 else 0, 5):
                dgg[i].append(zeros(3))
                dhh[i].append(zeros(2))
                dbb[i].append(db[i]*p[j-2] if j >= 2 else db[j]*p[i-2])
        m = range(5)
        r, dr, u = ric(diag(h, g), [diag(a, c) for a, c in zip(dh, dg)],
                       [[diag(dhh[i][j], dgg[i][j]) for j in m] for i in m],
                       diag(zeros(2), b), [diag(zeros(2), a) for a in db],
                       [[diag(zeros(2), dbb[i][j]) for j in m] for i in m])
        rh = ric(h, dh[:2], dhh[:2], zeros(2), [zeros(2)]*2, [[zeros(2)]*2]*2)[0]
        l = g.inv()
        w = l*b*l
        s = [l*a for a in dg]
        dt = [(l*db[i]-dg[i]*w).trace() for i in m]
        for i in range(2):
            dw = -s[i]*w-w*s[i].T+l*db[i]*l
            t = (l*b).trace()
            # Differentiate a = Wp - t Lp in the base.
            da = dw*p-dt[i]*l*p+t*s[i]*l*p
            pred = da-(t*l/2-w)*dg[i]*l*p-(w*dg[i]).trace()*l*p/2
            require(2*l*dr[i, 2:].T == pred, ("mixed", trial, i))
            counts[0] += 3
            for j in range(2):
                dw2 = -s[j]*w-w*s[j].T+l*db[j]*l
                ddt = (l*dbb[i][j]-s[i]*l*db[j]-dg[j]*dw-dgg[i][j]*w).trace()
                ddt -= sum(u[i][k, j]*dt[k] for k in range(2))
                ds = (l*dgg[i][j]-s[i]*s[j]).trace()
                ds -= sum(u[i][k, j]*s[k].trace() for k in range(2))
                pred0 = rh[i, j]-ds/2-(s[i]*s[j]).trace()/4
                require(r[i, j] == pred0, ("base", trial, i, j))
                counts[1] += 1
                k = dg[i]*l*dg[j]+dg[j]*l*dg[i]
                expr = (dw*dg[j]+dw2*dg[i]+w*k).trace()
                require(dr[i, j] == -ddt/2-expr/4, ("vary", trial, i, j))
                counts[2] += 1
    print("mixed, base, varied base checks", counts)


if __name__ == "__main__":
    run()
