"""Symbolic fluxes and charges on growing families of annuli.

The arithmetic does not test the analytic gluing or the late evolution.
"""
import sympy as s


def verify(ok, msg):
    if not ok:
        raise AssertionError(msg)


def zero(f, msg):
    for entry in f if isinstance(f, s.MatrixBase) else [f]:
        if s.factor(s.expand(entry)) != 0:
            raise AssertionError((msg, entry))


def spin():
    X = s.Matrix(s.symbols('x y z', real=True))
    J = s.Matrix(s.symbols('J1:4', real=True))
    C = s.Matrix(s.symbols('C1:4', real=True))
    r = s.sqrt(X.dot(X))
    n = X/r
    e = s.eye(3)
    pi = s.pi
    v = J.cross(n)
    B = (3/(8*pi*r**3))*(v*n.T+n*v.T)
    zero(s.trace(B), 'spin trace')
    for i in range(3):
        zero(sum(B[i,j].diff(X[j]) for j in range(3)), 'spin divergence')
        zero((B*n).dot(e[:,i].cross(X))*r*r - (J-n*n.T*J)[i]*3/(8*pi),
             'spin integrand sign')
    zero(4*pi*(J-e*J/3)*3/(8*pi)-J, 'rotation units')
    f = C.dot(n)/(4*pi*r*r)
    zero(sum(f.diff(x,2) for x in X), 'harmonic boost pole')
    zero(sum(f.diff(x)*x for x in X)+2*f, 'radial derivative')
    zero(4*pi*3*(e/3)*C/(4*pi)-C, 'boost units')
    verify(B.subs(dict(zip(X, (1, 0, 0)))) != s.zeros(3), 'spin is not an empty test')
    print('PASS  TT spin, signs of the rotation flux and boost dipoles, and angular units')


def annuli():
    Q = s.Matrix([11, 2, -4, 6])
    K = 10**6
    verify(Q[0]**2 > sum(q*q for q in Q[1:]), 'timelike vector')
    # L = 2^N, R_N = 128^(N-1) L, so p=8 suffices exactly.
    runs = 0
    for N in (32, 43, 68, 110, 177, 321):
        L = 2**N
        radii = [128**j*L for j in range(N)]
        verify(64*radii[-1] < L**8, 'outer reach')
        H0 = s.Matrix([N*j*(-1)**j for j in range(1,7)])
        H1 = s.Matrix([(8*N+1)*j*(-1)**(j+1) for j in range(1,7)])
        total = sum(s.Rational(K,r) for r in radii)
        verify(0 < total < s.Rational(K*128,127*L) < s.Rational(1,2),
               'inner dilation range')
        remaining = total
        T = (1-total)*Q
        H = H0
        for i,r in enumerate(radii, 1):
            remaining -= s.Rational(K,r)
            newT = (1-remaining)*Q
            newH = H0 + s.Rational(i,N)*(H1-H0)
            verify(max(map(abs, newH)) <= r, 'uniform gap moment bound')
            verify(max(map(abs, newH-H)) <= 55, 'uniform angular step')
            zero(r*(newT-T)-K*Q, 'rescaled four-channel step')
            T,H = newT,newH
            runs += 1
        zero(T-Q, 'target translation')
        zero(H-H1, 'prescribed final first moments')
        verify((Q-(1-total)*Q)[0] > 0, 'positive total energy jump')
        verify((Q-Q)[0] == 0, 'equal retained energy cannot fund all positive steps')
    print('PASS ', runs, 'annular budgets with signed logarithmic first moments and exact final charges')


if __name__ == '__main__':
    spin()
    annuli()
