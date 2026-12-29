"""Exact checks for rayenergy.tex including two different screen connections."""
from random import Random
import sympy as s

rng = Random(602369)

def rat():
    return s.Rational(rng.randint(-5, 5), rng.randint(1, 6))

def sym(n):
    a = s.Matrix(n, n, lambda i, j: rat())
    return a+a.T


def primitive():
    # Work directly in a rotating orthonormal frame, then impose
    # d tau = -K vol. The components of W may be arbitrary functions.
    x, y = s.symbols("x y", real=True)
    X, Y, A, B = [s.Function(u)(x, y) for u in "XYAB"]
    w = s.Matrix([X, Y])
    J = s.Matrix([[0, -1], [1, 0]])
    dw = s.Matrix.hstack(w.diff(x)+A*J*w, w.diff(y)+B*J*w)
    Q2 = 1+w.dot(w)
    p, q = list(dw.T*J*w/Q2)
    K = A.diff(y)-B.diff(x)
    assert s.cancel(q.diff(x)-p.diff(y)-2*dw.det()/Q2**2+(1-1/Q2)*K) == 0
    print("signed Gauss term in a rotating screen passed")


def jets(n=96):
    I = s.diag(-1, 1, 1, 1)
    for idx in range(n):
        P = s.Matrix([[1+rat()**2, rat()], [0, 1+rat()**2]])
        G = P.T*P
        Gi = G.inv()
        h = (1+rat()**2)**((idx % 7)-3)
        w = s.Matrix([rat(), rat()])*2**(idx % 13)
        Q2 = 1+w.dot(Gi*w)
        k = Q2/(2*h)
        m = s.Matrix([1, 0, 0, 1])
        N = h*m
        L = s.Matrix([k, *(P*Gi*w/h), k-1/h])
        e = s.Matrix.vstack(w.T, P, w.T)
        assert e.T*I*L == e.T*I*N == s.zeros(2, 1)
        assert e.T*I*e == G and (L.T*I*N)[0] == -1
        assert P*Gi*w == h*L[1:3, :]
        H, K = sym(2), sym(2)
        assert 2*(h*Gi*H).det()/Q2**2 == ((Gi*H).trace()**2-(Gi*H*Gi*H).trace())/(4*k**2)
        for i in range(2):
            u = s.Matrix(4, 4, lambda j, l: rat())
            Om = I*(u-u.T)
            # Random intrinsic connection coefficients in the given basis.
            C = s.Matrix(2, 2, lambda j, l: rat())
            zeta = rat()
            de = e*C + N*H[i, :] + L*K[i, :] + Om*e
            dN = e*Gi*K[i, :].T-zeta*N+Om*N
            Dw = de[0, :]-w.T*C
            assert Dw == h*H[i, :]+k*K[i, :]+(Om*e)[0, :]
            dP = de[1:3, :]-dN[1:3, :]*w.T/h
            expect = (P*Gi*w*K[i, :]-P*Gi*K[i, :].T*w.T)/h+(Om[1:3, 1:3]*P)
            assert dP-P*C == expect
            assert P.T*expect+expect.T*P == s.zeros(2)
        # The common frame cancels from d_v(w/k) on the bounded vectors.
        u = s.Matrix(4, 4, lambda j, l: rat())
        Om = I*(u-u.T)
        nu = s.Matrix([rat(), rat()])
        dv_e = e*Gi*H+L*nu.T+Om*e
        dv_k = (Om*L)[0]
        Z = w/k
        dZ = dv_e[0, :].T/k-w*dv_k/k**2
        F = e-L*Z.T
        assert F[0, :] == s.zeros(1, 2) and F.T*I*F == G
        assert dZ-H*Gi*Z-nu == (Om*F)[0, :].T/k
        dnorm = 2*Z.dot(Gi*dZ) - 2*Z.dot(Gi*H*Gi*Z)
        assert dnorm == 2*Z.dot(Gi*(nu+(Om*F)[0, :].T/k))
        assert 2*h/k == 1/k**2+Z.dot(Gi*Z)
    print(n, "exact tilted nonorthogonal screens and relative transport passed")


if __name__ == "__main__":
    primitive()
    jets()
