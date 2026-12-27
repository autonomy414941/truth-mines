"""Symbolic, off-shell and asymptotic checks for the vacuum corner.

Run with Python 3 and SymPy. The characteristic existence arguments in
the accompanying paper are analytic and are not replaced by these tests.
"""
import sympy as S


def vacuum_and_recurrence():
    q,r,x,y = S.symbols("q r x y", real=True)
    coord = q,r,x,y
    c,P = (S.Function(f)(r) for f in ("c","P"))
    a = -c*y*y/2
    h = P*(x*x-y*y)+c*c*y**4/6+c*(x**3-3*x*y*y)+c*x*q
    g = S.Matrix([[0,-1,0,0],[-1,h,a,0],[0,a,1,0],[0,0,0,1]])
    D = S.diff
    I = range(4)
    inv = S.Matrix([[a**2-h,-1,a,0],[-1,0,0,0],[a,0,1,0],[0,0,0,1]])
    assert S.expand(g*inv-S.eye(4)) == S.zeros(4)
    C = [S.Matrix(4,4,lambda i,j:S.expand(sum(
        inv[k,l]*(D(g[i,l],coord[j])+D(g[j,l],coord[i])-D(g[i,j],coord[l]))/2
        for l in I))) for k in I]
    # Do not use the constant volume simplification in the Ricci trace.
    Ric = S.Matrix(4,4,lambda i,j:S.expand(sum(
        D(C[k][i,j],coord[k])-D(C[k][i,k],coord[j])
        +sum(C[k][k,l]*C[l][i,j]-C[k][j,l]*C[l][i,k] for l in I) for k in I)))
    assert Ric == S.zeros(4),Ric
    for k in I:
        for i in I:
            assert S.expand(C[k][i,0]+int(k==0 and i==1)*c*x/2) == 0
    print("All 16 Ricci components and recurrence for arbitrary c(r), P(r) passed")

    A,p,s,w,m = [S.Function(name)(r) for name in ('A','p','s','w','m')]
    B = S.Function('B')(r,x,y)
    vec = [-D(A,r)*q+B,A,p-w*y,s+w*x]

    def lie(vec):
        return S.Matrix(4,4,lambda i,j:S.expand(sum(
            vec[k]*D(g[i,j],coord[k])+g[k,j]*D(vec[k],coord[i])
            +g[i,k]*D(vec[k],coord[j]) for k in I)))
    T = lie(vec)
    curl = D(T[1,3],x)-D(T[1,2],y)
    assert not S.expand(curl-(D(A*c,r)*y+c*(s+w*x)+2*D(w,r)))
    T = lie([-D(A,r)*q+D(p,r)*x+m,A,p,0])
    assert S.expand(T[1,2]+D(A*c,r)*y**2/2)==0 and not T[1,3]
    terms = S.Poly(T[1,1],x,y,q)
    assert S.expand(terms.coeff_monomial(x**3)-A*D(c,r)-2*D(A,r)*c)==0
    assert S.expand(terms.coeff_monomial(q)-p*c-2*D(A,r,2))==0
    assert S.expand(lie([m,0,0,0])[1,1]-m*c*x+2*D(m,r))==0
    print("Independent Killing-equation coefficients passed")


def rosen_and_corner():
    """Check the longitudinal and perturbing terms, including the inverse powers."""
    r,u,x,y = S.symbols("r u x y",real=True)
    coord = u,r,x,y
    p,z = [S.Function(f)(r) for f in ('p','z')]
    c,J = S.symbols("c J")
    X,Y = p*x,z*y
    w = -c*Y**2/2
    d0 = (p*S.diff(p,r)*x*x+z*S.diff(z,r)*y*y)/2
    q = u+d0
    cubic = X**3-3*X*Y*Y
    h = J*(X**2-Y**2)+c*c*Y**4/6+c*cubic+c*X*q
    g = S.Matrix([[0,-1,0,0],[-1,h,w,0],[0,w,1,0],[0,0,0,1]])
    L = S.Matrix([q,r,X,Y]).jacobian(coord)
    h0 = 2*w*S.diff(p,r)*x+c**2*Y**4/6+c*cubic+c*X*d0
    expected = S.Matrix([[0,-1,0,0],[-1,h0+u*c*X,w*p,0],[0,w*p,p*p,0],[0,0,0,z*z]])
    eq = (L.T*g*L-expected).subs({S.diff(p,r,2):J*p,S.diff(z,r,2):-J*z})
    assert S.expand(eq)==S.zeros(4)
    print("Rosen transformation including the q-linear term passed")
    s,d = S.symbols('s d',positive=True)
    P,Q = -s**d,u*s**(1-d)
    L = S.Matrix([P,Q,x,y]).jacobian((u,s,x,y))
    tail = S.Matrix([[-2*(1-d)*Q/((-P)*d**2)+(s**(2-2*d)*h0+s**(1-d)*Q*c*X)/d**2,
                      -1/d,s**(1-d)*w*p/d,0],
                     [-1/d,0,0,0],[s**(1-d)*w*p/d,0,p*p,0],[0,0,0,z*z]])
    flip = S.diag(1,-1,1,1)
    assert (L.T*tail*L-flip*expected*flip).applyfunc(S.simplify)==S.zeros(4)
    assert S.simplify(tail.det()+p*p*z*z/d**2)==0
    print("Corner pullback and determinant for symbolic exponent passed")


def optical():
    """Verify both Schur complements and a scalar null-graph identity."""
    A,W,H,m,n,p,q,r,u,v = S.symbols("A W H m n p q r u v")
    j,k,l = S.symbols("j k l")
    g0 = S.Matrix([[j,k],[k,l]])
    J = S.Matrix([[1,0],[u,v]])
    grad = S.Matrix([m,n])
    w = S.Matrix([W,0])
    B = g0.inv()*(grad-w)
    a = (H-(grad-w).dot(B))/2
    dr = S.Matrix([[0,1,0,0]])
    dU = S.Matrix([[1,0,0,0]])
    dx = S.Matrix([[0,0,1,0],[0,0,0,1]])
    xU = S.Matrix([p,q])
    X = J*dx+xU*dU+B*dr
    t = A*dU+a*dr+grad.T*X
    g = -t.T*dr-dr.T*t+X.T*g0*X+dr.T*w.T*X+X.T*w*dr+H*dr.T*dr
    h = J.T*g0*J
    b = -J.inv()*xU
    z = dx-b*dU
    g1 = -A*(dU.T*dr+dr.T*dU)+z.T*h*z
    assert (g-g1).applyfunc(S.cancel)==S.zeros(4)
    print("Null graph and transport orthogonalization passed")
    # Reuse independent generic coefficients on the first optical product.
    h = g0
    b = S.Matrix([p,q])
    Cv = r
    Cu = -b.dot(grad)-A*grad.dot(h.inv()*grad)/2
    C = Cv*dr+Cu*dU+grad.T*dx
    b2 = b+A*h.inv()*grad
    lhs = -A*(dU.T*C+C.T*dU)+(dx-b*dU).T*h*(dx-b*dU)
    rhs = -A*Cv*(dU.T*dr+dr.T*dU)+(dx-b2*dU).T*h*(dx-b2*dU)
    assert (lhs-rhs).applyfunc(S.cancel)==S.zeros(4)
    assert S.cancel(Cu+b2.dot(grad)-A*grad.dot(h.inv()*grad)/2)==0
    print("Second null graph and transport of its radial argument passed")
    # One-dimensional foliation in the companion plane wave.
    x,y = S.symbols("x y")
    Q = v+v*x*x/(2*(1+u*v))
    bp = S.diff(Q,x)
    assert S.cancel(S.diff(Q,u)+bp**2/2)==0
    assert S.cancel(S.diff(Q,v)-(1+x*x/(2*(1+u*v)**2)))==0
    assert S.cancel(S.diff(bp,x)-v/(1+u*v))==0
    print("Companion re-foliation eikonal, lapse and shape derivative passed")


if __name__ == "__main__":
    vacuum_and_recurrence()
    rosen_and_corner()
    optical()
