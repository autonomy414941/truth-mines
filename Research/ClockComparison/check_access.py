"""Independent formula and obstruction tests for access.tex. Python 3/SymPy."""
from fractions import Fraction as Q
from random import Random
from math import sqrt
import sympy as S

rnd = Random(235)
def small():
    return S.Rational(rnd.randint(-9, 9), 41)

def check_momentum():
    for n in [2, 3, 4]:
        for rep in range(40):
            M = S.eye(n) + S.Matrix(n, n, lambda i, j: small() if j <= i else 0)
            A = M.det()
            a = M.T*M
            N = 1+small()
            B = S.Matrix([small() for j in range(n)])
            g = S.Matrix.vstack(S.Matrix([[-N*N+B.dot(a*B)]]).row_join(B.T*a),
                                (a*B).row_join(a))
            W = N*A
            assert -g.det() == W*W
            # independent positive time derivative and spatial slope
            p = S.Matrix([2+small()]+[small() for _ in range(n)])
            V = -W*g.inv()*p
            avg = 0
            for e in S.eye(n).columnspace():
                for sign in [-1, 1]:
                    k = S.Matrix([-1]).col_join(B+N*sign*M.inv()*e)/N
                    assert k.dot(g*k) == 0
                    h = (-N*k).dot(p)
                    assert h > 0 and k.dot(g*V) == A*h
                    avg += A*h/(2*n)
            assert avg == N*V[0]
            # P^t times the projected measure on a null graph
            ell = -g*(-k)/(-(g*(-k))[0])
            P = -W*g.inv()*ell
            tangent = -k*N
            assert P[0] > 0 and P == tangent*P[0] and P.dot(ell) == 0
            assert P[0]*(-(g*tangent)[0]) == W
    print("120 exact shifted metrics, null flux moment and screen Jacobian")

def check_optical():
    # vacuum along one null congruence, including varying chart time
    t = S.symbols('t', positive=True)
    for i in range(20):
        a, b = (1+small() for _ in range(2))
        l = t + (1+small())*t*t
        rho = l.diff(t)
        Phi = 1/rho
        scales = (1-a*l, 1-b*l)
        theta = -sum(f.diff(t)/f for f in scales)
        norm2 = sum((f.diff(t)/f)**2 for f in scales)
        c = rho.diff(t)/rho
        assert S.cancel(theta.diff(t)-norm2-c*theta) == 0
        assert S.cancel((rho*theta).diff(t)-rho*norm2-2*c*rho*theta) == 0
        assert S.cancel(Phi*Phi.diff(t)+c*Phi**2) == 0
    print("20 vacuum affine pencils with variable speed, both weighted signs")

def check_killing():
    # Straight horizontal rays with area loss. Terminate each on an
    # irregular label-dependent edge. Extension past this edge would
    # incorrectly remove a strictly positive loss in the integration.
    t = S.symbols("t")
    w = t**2*(2-t)**2
    for i in range(40):
        b = 1+small()
        k = S.Rational(1, 3)+small()
        a = (2-k*t)**2
        lhs = S.integrate(w.diff(t)*a, (t,0,b))
        cost = -S.integrate(w*a.diff(t), (t,0,b))
        assert lhs-cost == (a*w).subs(t,b) > 0
    print("40 truncations with both density and terminal loss")

def check_inversion():
    q = S.symbols('q', nonnegative=True)
    V, Fv = S.symbols('V Fv', positive=True)
    c = S.Rational(4,5)
    x, a = S.symbols('x a', positive=True)
    v0 = V-2*q*x*Fv/a
    lam = c*v0/(1+2*c*q)+x*Fv/a
    assert S.cancel(lam-(c*V+x*Fv/a)/(1+2*c*q)) == 0
    # Inverse metric and density in the order (v,x,z,w)
    Fx,Fz,Fw = S.symbols('Fx Fz Fw')
    J = S.eye(4)
    J[0,:] = S.Matrix([[Fv,Fx,Fz,Fw]])
    gt = J.T*S.diag(-1,1,1,1)*J
    A = S.simplify(Fv*gt.inv())
    assert S.cancel(A[0,0]-(Fx**2+Fz**2+Fw**2-1)/Fv) == 0
    assert list(A[1:,0]) == [-Fx,-Fz,-Fw]
    assert gt.det() == -Fv**2
    # Sharp diameter algebra with exact rational margins.
    assert 2*Q(3,4)*(2-Q(3,4))-4*Q(9,10)**2*Q(1,100)>Q(18,10)
    for j in range(40):
        k = 16**j
        L = 10000*(1+k)
        u = Q(2)**(j-13)
        # r=U''/U' in terms of u=1/d. Absorb the negative 2k term.
        r = L+u*u-2*u**3/(L+u*u)
        assert r > L//2 and r-2*k>1000 and r>200*k
    # Summable transverse lengths even though each tail of the
    # centres can revisit any rational subinterval.
    for j in (1,3,5,10,15):
        tail = sum(2*sqrt(i)/4**i for i in range(j,100))
        assert tail <= 3.12*sqrt(j)/4**j
    print("Mass transport, inverse wave operator, dense zero-measure tails")

if __name__ == "__main__":
    check_momentum()
    check_optical()
    check_killing()
    check_inversion()
