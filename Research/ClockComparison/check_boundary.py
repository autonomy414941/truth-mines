"""Independent checks of path comparison and the quantitative optical cost in boundary.tex."""
from math import factorial

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

def symbolic():
    a,b,u,v,w,da,db,dw = sp.symbols("a b u v w da db dw")
    def tf(x,y):
        return sp.Matrix([[x,y],[y,-x]])
    A, W = tf(a,b), tf(u,v)
    X, dX = A+w*sp.eye(2),tf(da,db)+dw*sp.eye(2)
    Q = (dX.T*dX-X.T*W*X).trace()
    assert sp.expand(Q-2*dw**2-2*da**2-2*db**2+4*w*(a*u+b*v))==0
    # The real covariance for Taylor coefficients W^(j)(0).
    r = sp.Rational
    C = sp.Matrix(4,4,lambda i,j:(r(1,i+j+3)-r(1,i+2)*r(1,j+2))/
                                      (factorial(i+1)*factorial(j+1)))
    assert all(C[:j,:j].det()>0 for j in range(1,5))
    assert C[3,3]==r(1,8100)
    # Each of two TT polarizations on the screen of the counterpropagating ray,
    # with one extra factor xi(L)=-2 per differentiation.
    rank = sp.diag(*[2*(-2)**j for j in range(4) for k in range(2)]).rank()
    assert rank==8
    print("trace-free cancellation, 8 components, Taylor covariance det", C.det())


def plane_wave():
    # Exact Brinkmann plane wave -2 du dv+dx^2-x^T W(u)x du^2.
    # An arbitrary null variation x=X(u)z has v'=z^T(X'^T X'-X^T W X)z/2.
    # End slices t=(u+v)/sqrt(2) constant, y=(u-v)/sqrt(2).
    u = sp.Symbol("u")
    W = sp.Matrix([[1-u, 3*u**2-2*u], [3*u**2-2*u,u-1]])
    w = 1+u-u**2+u**3
    def primitive(Z):
        return Z.applyfunc(lambda z:sp.integrate(z,(u,0,u)))
    def total(Z):
        return primitive(Z).subs(u,1)
    H = primitive(w*W)
    A = primitive(total(H)-H)
    assert A.subs(u,0)==sp.zeros(2) and A.subs(u,1)==sp.zeros(2)
    X = w*sp.eye(2)+A
    index = total(X.diff(u).T*X.diff(u)-X.T*W*X)
    var = total((H-total(H))**2).trace()
    boundary = total(sp.Matrix([[2*w.diff(u)**2]]))[0]-var
    assert var>0 and sp.expand(index.trace()-boundary)==0
    # Verify the second fundamental form term and energy normalization.
    a,b,c = sp.symbols("a b c")
    B = sp.Matrix([[a,b],[b,c]])
    p,q = sp.symbols("p q")
    Z = sp.Matrix([p,q])
    end = X.subs(u,1)*Z
    terminal_y_change = -(Z.T*index*Z)[0]/sp.sqrt(2)
    pulled = terminal_y_change+(end.T*B*end)[0]/2
    B0 = sp.hessian(pulled,(p,q))/w.subs(u,0)**2
    assert sp.simplify((w.subs(u,1)**2*B.trace()-w.subs(u,0)**2*B0.trace())
                       /sp.sqrt(2)-boundary)==0
    print("exact null variations in rotating Brinkmann wave, cost",var)


def numerical():
    # Integrate actual screen equations with noncommuting tidal matrices.
    rng = np.random.default_rng(6623)
    def shape(x,y):
        return np.array([[x,y],[y,-x]])
    nodes, weights = np.polynomial.legendre.leggauss(100)
    count = 0
    for _ in range(64):
        a,b,c,d,e = rng.normal(size=5)
        freq = rng.uniform(.1,11.)
        L = rng.uniform(.05,.95)
        def W(t):
            return shape(a*np.cos(freq*t)+b*t, c*np.sin(1.4*freq*t)+d*t*t)
        def w(t):
            return 1+e*t*(1-t)
        def ode(t,Z):
            U,V = Z[:4].reshape(2,2),Z[4:8].reshape(2,2)
            return np.stack([V,-W(t)@U,W(t),w(t)*W(t)]).ravel()
        D = rng.normal(size=(2,2))*.18
        D += D.T.copy()
        for mode in (0,1):
            ode0 = np.stack([np.eye(2),D,np.zeros((2,2)),np.zeros((2,2))]).ravel()
            if mode:
                ode0[:4],ode0[4:8] = np.zeros(4),np.eye(2).ravel()
            sample = solve_ivp(ode,(0,L),ode0,rtol=1e-12,atol=1e-14,
                               method="DOP853",dense_output=True)
            times = (nodes+1)*L/2
            U,V,H,G = sample.sol(times).T.reshape(-1,4,2,2).transpose(1,0,2,3)
            T = sample.sol(L).reshape(4,2,2)
            if np.min(np.linalg.det(U))<1.e-11 or np.linalg.det(T[0])<=0:
                continue
            end = np.trace(T[1]@np.linalg.inv(T[0]))
            def norm2(Y):
                return np.dot(weights*L/2,(Y**2).sum(axis=(1,2)))
            def var(X):
                return norm2(X-np.einsum("k,kij->ij",weights/2,X))
            B = V@np.linalg.inv(U)
            S = B-np.trace(B,axis1=1,axis2=2)[:,None,None]*np.eye(2)/2
            assert var(H)<=9*norm2(S)+1.e-9
            if not mode:
                assert end<=D.trace()-var(H)+1.e-8
                rate = L*np.dot(weights,(e*(1-2*times))**2)
                assert end*w(L)**2<=D.trace()+rate-var(G)+1.e-8
            count += 1
    assert count>=100
    print("actual plane wave Jacobi, weighted expansion and shear comparisons",count)


def crease():
    # Union side below a V graph. Smooth upper mean curvature becomes more negative.
    for eta in (.8,.04,.001):
        for a in (.1,1.,10.):
            x = np.linspace(-2,2,1001)
            h = np.sqrt(x*x+eta*eta)
            first,second = a*x/h, a*eta*eta/h**3
            mean = -second/(1+first*first)**1.5
            assert np.all(mean<0) and abs(mean[500]+a/eta)<1.e-8
    print("outward crease sign passed")


if __name__=="__main__":
    symbolic()
    plane_wave()
    numerical()
    crease()
