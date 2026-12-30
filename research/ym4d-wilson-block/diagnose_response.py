"""Numerical cross-check of the frustrated boundary cell, separate from proofs.

Direct quaternion products and the full spatial-link Hessian in temporal
gauge. No use of the lower and upper comparison forms to compute the response.
Reduced depths only. Standard Python 3.10+.
"""
from math import cos, sin, pi, sqrt, isfinite
from pathlib import Path
from runpy import run_path

data = run_path(str(Path(__file__).with_name("verify_homogeneous.py")))
add, signs, force, cell, check = (data[n] for n in ("add", "signs", "force", "cell", "check"))
unit = (1., 0., 0., 0.)
axes = [(0., float(i == 0), float(i == 1), float(i == 2)) for i in range(3)]
a, c, _ = zip(*(tuple(map(float, force(z))) for z in range(6)))
OMEGA = (.5, 1., 1., 1., 1., .5)


def dot(x, y):
    return sum(u*v for u, v in zip(x, y, strict=True))


def mul(q, p):
    w, x, y, z = q
    b, i, j, k = p
    return (w*b-x*i-y*j-z*k, w*i+x*b+y*k-z*j,
            w*j+y*b+z*i-x*k, w*k+z*b+x*j-y*i)


def inv(q):
    w, x, y, z = q
    return w, -x, -y, -z


def exp(q):
    t = sqrt(dot(q, q))
    if t < 1e-25:
        return unit
    return (cos(t), *(x*sin(t)/t for x in q))


def scalar(qs):
    q = unit
    for p in qs:
        q = mul(q, p)
    return q[0]


def angles(H):
    # Solve the scalar Euler equations as a fixed-point system. We check
    # the resulting first variation on all 132*H coordinates separately.
    from math import asin
    r = [pi]+[0.]*H
    for _ in range(100):
        v = r+[r[-1]]
        r = [pi]+[asin(.5*(sin((v[j-1]-v[j])/4)-sin((v[j]-v[j+1])/4)))
                  for j in range(1, H+1)]
    return [(pi-x)/4 for x in r]


def problem(H, axis):
    atoms = list(cell((1, 1, 5)))
    edges = [p for p in atoms if len(p) == 2]
    faces = [p for p in atoms if len(p) == 3]
    base, terms = {}, []
    u = angles(H)
    for t in range(H+1):
        for x, i in edges:
            if i == 2:
                q = unit
            else:
                s, d = signs(x, i)
                q = tuple(s*p for p in exp([d*u[t]*p for p in axes[axis][1:]]))
            base[t, x, i] = q
            if t > 0:
                w = .25 if i == 2 else .5*OMEGA[x[2]]
                terms.append((w, [((t-1, x, i), 1), ((t, x, i), -1)]))
        if t:
            for x, i, j in faces:
                w = OMEGA[x[2]] if j == 1 else .5
                terms.append((w, [((t, x, i), 1), ((t, add(x, i), j), 1),
                                  ((t, add(x, j), i), -1), ((t, x, j), -1)]))
    variables = [e for e in base if e[0]]
    check(len(terms) == 70*H and len(variables) == 44*H)
    return base, variables, terms


def evaluate(q, terms):
    return sum(w*(1-scalar([q[e] if d == 1 else inv(q[e]) for e, d in f]))
               for w, f in terms)


def hessian(base, variables, terms):
    ids = {e: 3*j for j, e in enumerate(variables)}
    n = 3*len(variables)
    grad = [0.]*n
    A = [[0.]*n for _ in range(n)]
    for w, f in terms:
        q = [base[e] if d == 1 else inv(base[e]) for e, d in f]
        val = w*scalar(q)
        ds = []
        for j, (e, d) in enumerate(f):
            if e not in ids:
                continue
            for k, axis in enumerate(axes):
                z = mul(base[e], axis)
                if d < 0:
                    z = inv(z)
                h = ids[e]+k
                ds.append((j, h, z))
                A[h][h] += val
                grad[h] -= w*scalar(q[:j]+[z]+q[j+1:])
        for j, h, p in ds:
            for k, g, v in ds:
                if k <= j:
                    continue
                m = -w*scalar(q[:j]+[p]+q[j+1:k]+[v]+q[k+1:])
                A[h][g] += m
                A[g][h] += m
    check(max(map(abs, grad)) < 1e-13)
    return A


def forcing(base, variables, mode, color):
    out = []
    for e in variables:
        t, x, i = e
        if t != 1 or i == 2:
            out.extend([0.]*3)
        else:
            s, d = signs(x, i)
            z = x[2]
            out.extend(.5*s*d*mode[z]*OMEGA[z]*mul(base[e], u)[color+1]
                       for u in axes)
    return out


def solver(A, keep):
    # Strict Cholesky on a transverse complement of the two orbit modes.
    B = [[A[i][j] for j in keep] for i in keep]
    n = len(B)
    minimum = 1000.
    for j, row in enumerate(B):
        p = row[j]-sum(v*v for v in row[:j])
        check(p > 1e-9, "nonpositive transverse pivot")
        minimum = min(p, minimum)
        row[j] = sqrt(p)
        for k in range(j+1, n):
            r = B[k]
            r[j] = (r[j]-sum(row[m]*r[m] for m in range(j)))/row[j]

    def solve(f):
        y = []
        for i, row in enumerate(B):
            y.append((f[keep[i]]-sum(row[j]*y[j] for j in range(i)))/row[i])
        for i in reversed(range(n)):
            y[i] = (y[i]-sum(B[j][i]*y[j] for j in range(i+1, n)))/B[i][i]
        x = [0.]*len(A)
        for j, val in zip(keep, y, strict=True):
            x[j] = val
        check(max(abs(dot(row, x)-t) for row, t in zip(A, f, strict=True)) < 2e-11,
              "Euler equation including both discarded coordinates")
        return x
    return solve, minimum


def full_check(H, axis):
    B, variables, terms = problem(H, axis)
    A = hessian(B, variables, terms)
    n = len(A)
    check(variables[0] == (1, (0, 0, 0), 0))
    # Differentiate the entire family by conjugation. Test the nullspace
    # before pinning the first link's transverse direction.
    for ax in axes:
        v = []
        for e in variables:
            q = mul(mul(inv(B[e]), ax), B[e])
            v.extend(q[j]-ax[j] for j in (1, 2, 3))
        check(max(abs(dot(row, v)) for row in A) < 5e-13)
    keep = [i for i in range(n) if i >= 3 or i == axis]
    solve, pivot = solver(A, keep)
    linear = [forcing(B, variables, mode, color)
              for mode in (a, c) for color in range(3)]
    W = [solve(f) for f in linear]
    G = [[.5*dot(f, v) for v in W] for f in linear]
    check(max(abs(G[i][j]) for i in range(6) for j in range(6) if i % 3 != j % 3) < 5e-12)
    for j in (0, 1):
        diag = [G[i][i] for i in range(3*j, 3*j+3)]
        parallel = diag.pop(axis)
        check(parallel <= (1., 1.25)[j] and min(diag) > 3)
        check(abs(diag[0]-diag[1]) < 1e-11)
    chosen = [l+r for l, r in zip(W[0], W[4], strict=True)]
    gain = G[0][0]+G[4][4]
    expected = 9*cos(angles(H)[1])-gain
    reference = evaluate(B, terms)
    vals = []
    for t in (2e-4, -2e-4, 1e-4, -1e-4):
        field = B.copy()
        for j, e in enumerate(variables):
            field[e] = mul(B[e], exp([t*y for y in chosen[3*j:3*j+3]]))
        for e in B:
            time, x, i = e
            if time or i == 2:
                continue
            s, d = signs(x, i)
            field[e] = tuple(s*z for z in exp([t*d*p for p in force(x[2])]))
        vals.append((evaluate(field, terms)-reference)/t**2)
    extrap = (4*(vals[2]+vals[3])-(vals[0]+vals[1]))/6
    check(isfinite(extrap) and abs(extrap-expected) < 3e-5)
    print(f"H={H}, axis={axis}, dimension={n}, pivot={pivot:.4g},",
          f"joint gain={gain:.8f}, direct error={abs(extrap-expected):.2g}")
    return gain


if __name__ == "__main__":
    for depth in (1, 2, 4):
        x, y, z = (full_check(depth, k) for k in range(3))
        check(z-max(x, y) > 1.0)
    print("Reduced-depth diagnostic only. The proof uses no floating-point inputs.")
