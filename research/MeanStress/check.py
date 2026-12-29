"""Exact 5D Killing flux, flat connection and null pressure tests."""
from pathlib import Path
from random import Random
from runpy import run_path
from sympy import Matrix, diag, eye, zeros, symbols

ric = run_path(str(Path(__file__).resolve().parents[1]/'LocalCharges'/'check.py'))['ric']
rng = Random(155101)


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def mat(m, n):
    return Matrix(m, n, lambda i, j: rng.randrange(-3, 4))


def sym(n):
    a = mat(n, n)
    return a+a.T


def metric(flat):
    # 0,1,2 are fiber, 3,4 are base. Include nonintegrable orbit
    # connections in the tests of the full raised current.
    z = zeros(5)
    u = eye(3)
    u[1:, 0] = mat(2, 1)
    G = u.T*diag(-2, 1, 3)*u
    h = mat(2, 2)
    h = eye(2)+h.T*h
    B = diag(G, h)
    a = eye(5)
    a[:3, 3:] = mat(3, 2)
    b = [z]*3+[diag(sym(3), sym(2)) for i in range(2)]
    if flat:
        c = [z]*5
    else:
        c = [z]*3+[z.copy(), z.copy()]
        for j in (3, 4):
            c[j][:3, 3:] = mat(3, 2)
    g = a.T*B*a
    dg = [a.T*v*a+w.T*B*a+a.T*B*w for v, w in zip(b, c)]
    d2 = [[z]*5 for _ in range(5)]
    for i, j in [(3, 3), (3, 4), (4, 4)]:
        d = c[i].T*b[j]*a+c[j].T*b[i]*a+c[i].T*B*c[j]
        d2[i][j] = d2[j][i] = d+d.T+a.T*diag(sym(3), sym(2))*a
    R, _ = ric(g, dg, d2)
    l = g.inv()
    k = l*R
    trace = zeros(2, 1)

    def exterior(p, j):
        q = Matrix.hstack(*(x[:, j] for x in p))
        return q.T-q

    for j in range(3):
        F = l*exterior(dg, j)*l
        trace += F[3:, j]
        d = zeros(1, 5)
        for i in (3, 4):
            deriv = l*exterior(d2[i], j)*l-l*dg[i]*F-F*dg[i]*l
            d += deriv[i, :]+(l*dg[i]).trace()*F[i, :]/2
        check(d == -2*k[:, j].T, 'raised current sign')
    if flat:
        t = Matrix([(G.inv()*b[i][:3, :3]).trace() for i in (3, 4)])
        check(trace == h.inv()*t, 'trace current')
        check(all((l*exterior(dg, j)*l)[3:, 3:] == zeros(2)
                  for j in range(3)), 'flat connection')


def forces():
    # The angular inverse block on T-annihilating covectors.
    u, v, a, b, c = symbols('u v a b c')
    A = diag(-1, 1)
    J = Matrix([[a, b], [b, c]])
    p = Matrix([1, 1])
    q = Matrix([1, -1])
    S = p*p.T*u+q*q.T*v
    check((A*S).trace() == 0, 'null stress')
    H = -A*J*A
    check(((S*A*H*A).trace()+u*p.dot(J*p)+v*q.dot(J*q)).expand() == 0,
          'derivative at fixed covectors')
    # Both gradient tests can balance without either gradient being zero.
    for x, y in [(1, 0), (0, 1)]:
        J = Matrix([[x, x+y], [x+y, -x]])
        check((p.dot(J*p) == 2 and q.dot(J*q) == -2), 'balanced opposite lines')


if __name__ == '__main__':
    for f in [True, False]:
        for sample in range(8):
            metric(f)
    forces()
    print('PASS: 16 invariant 5D jets, all raised Killing currents, '
          '8 flat orbit trace tests, fixed-momentum balance.')
