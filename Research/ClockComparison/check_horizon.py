"""Matrix and plane metric checks for horizon.tex.

The exact series test uses independent shear and non-diagonal jets. The
analytic examples compare the full determinant at finite scale with the
continuous area-only inequality. Values are dimensionless.
"""
from fractions import Fraction
import numpy as np
import sympy as s


def series_coefficients():
    r, dr, ddr, a, b, u, v = s.symbols("r r1 r2 a b u v", real=True)
    # At the centre P = Id and det P = 1 up to second order.
    V = s.Matrix([[a, b], [b, -a]])
    W = s.Matrix([[u, v], [v, 2*(a*a+b*b)-u]])
    assert W.trace() == (V*V).trace()
    f0, f1, f2 = r**(-2), -2*dr/r**3, 6*dr**2/r**4 - 2*ddr/r**3
    # C2 gives the coefficient multiplying d^2 in the interval average
    # of f P. Midpoint and length d are the independent variables.
    C2 = (f0*W + 2*f1*V + f2*s.eye(2))/24
    det2 = f0*C2.trace()
    mean_sq2 = f0*f2/12
    prod2 = (f0*f2 - f1**2)/4
    assert s.simplify(det2-mean_sq2-(V*V).trace()/(24*r**4)) == 0
    assert s.simplify(prod2-mean_sq2 + ddr/(3*r**5)) == 0
    assert s.simplify(det2-prod2-(ddr+r*(V*V).trace()/8)/(3*r**5)) == 0
    print("non-diagonal second variation and shear coefficient 1/8 passed")


def distance():
    # In the inverse metric with H = 0, C = 0, dS^2 = -4S.
    T, R = s.symbols("t r")
    A = s.Matrix([[3, 1], [1, 2]])
    Ginv = s.Matrix([[2, -1], [-1, 4]])
    x1, x2 = s.symbols("x1 x2")
    x = s.Matrix([x1, x2])
    Ai = A.inv()
    val = 2*T*R - T*x.dot(Ai*x)
    val_t = 2*R - x.dot(Ai*x) + T*x.dot(Ai*Ginv*Ai*x)
    dx = s.Matrix([val.diff(x1), val.diff(x2)])
    assert s.expand(-2*val.diff(R)*val_t+dx.dot(Ginv*dx)+4*val) == 0
    hess = s.hessian(val, (x1, x2))
    assert s.simplify((Ginv*hess).trace()+2*T*(Ginv*Ai).trace()) == 0
    # d lambda = a dv and W = a U with a' = c a
    a, c, h, dU, dt, U = s.symbols("a c h dU dt U")
    form = -2*(a*dU + c*a*U*dt/a)*dt/a + h*(dt/a)**2
    assert s.simplify(form+2*dU*dt-(h-2*c*a*U)*(dt/a)**2) == 0
    print("time-separation eikonal, angular trace and lapse change passed")


def finite_tests():
    # Smooth Ricci-flat anisotropic plane, G = diag(cos(t)^2,cosh(t)^2).
    t = np.linspace(0.005, 1.35, 750)
    ratio = np.sin(t)*np.sinh(t)/t**2
    assert np.all(np.diff(ratio) < 0) and np.all(ratio < 1)
    # Constant area with changing eigen-directions. The determinant fails
    # although the scalar chord has equality.
    flip = np.cosh(0.7)**2 - np.sinh(0.7)**2*(np.sin(t)/t)**2
    assert np.all(flip > 1)
    # A flat congruence with nontrivial shear and non-round sections.
    # G=diag((1+a t)^2,(1+b t)^2).  Its comparison has exact equality.
    for i in range(1, 33):
        a, b, x = Fraction(i, 13), Fraction(-1, 17), Fraction(i, 33)
        ma = (1+a*x)*(1+b*x)
        av1 = (1-1/(1+a*x))/(a*x)
        av2 = (1-1/(1+b*x))/(b*x)
        assert ma*av1*av2 == 1
    print("flat exact cases 32, nonflat vacuum ratio %.9f, rotating countertest %.9f"
          % (ratio[-1], flip[-1]))


from itertools import product
from random import Random


rng = Random(620391)
Q = s.Rational
I, A = range(4), range(2)
pairs = list(product(A, repeat=2))


def rand():
    return Q(rng.randint(-7, 7), rng.randint(1, 6))


def ricci(g, dg, ddg):
    """Coordinate Ricci from direct differentiation of the Koszul formula."""
    n = g.rows
    D = range(n)
    inv = g.inv()
    di = [-inv*m*inv for m in dg]
    lo = [[[((dg[j][i,k] + dg[k][i,j] - dg[i][j,k])/2)
           for k in D] for j in D] for i in D]
    G = [[[sum(inv[i,m]*lo[m][j][k] for m in D)
          for k in D] for j in D] for i in D]

    def dG(a, i, j, k):
        return sum(di[a][i,m]*lo[m][j][k]+inv[i,m]*(
            ddg[a][j][m,k]+ddg[a][k][m,j]-ddg[a][m][j,k])/2 for m in D)
    return s.Matrix(n, n, lambda j,k: sum(dG(i,i,j,k)-dG(k,i,j,i)
        + sum(G[i][i][m]*G[m][j][k]-G[i][k][m]*G[m][j][i] for m in D) for i in D))


def test_jets(iters=60):
    h, b1, b2, a, c, d = base = s.symbols("h b1 b2 a c d")
    gamma = s.Matrix([[a,c],[c,d]])
    B = s.Matrix([b1,b2])
    g = s.zeros(4)
    g[0,1] = g[1,0] = -1
    g[1,1] = h+B.dot(gamma*B)
    g[1,2:] = (gamma*B).T
    g[2:,1] = gamma*B
    g[2:,2:] = gamma
    # Six independent entries, arbitrary first and all symmetric second jets.
    first = [s.symbols("f%d_0:6" % i) for i in I]
    second = {(i,j):s.symbols("g%d%d_0:6" % (i,j)) for i,j in product(I,I) if i<=j}

    def dd(i, obj):
        vec = list(zip(base, first[i]))
        vec += [(u,v) for j in I for u,v in zip(first[j],second[min(i,j),max(i,j)])]
        if isinstance(obj,s.MatrixBase):
            return obj.applyfunc(lambda x: dd(i,x))
        return sum(v*obj.diff(u) for u,v in vec if u in obj.free_symbols)
    dg = [dd(i,g) for i in I]
    ddg = [[dd(j,m) for j in I] for m in dg]
    H = dd(0,gamma)/2
    z = (gamma*dd(0,B))/2
    p = s.Matrix([dd(j+2,h)/2 for j in A])
    ss = dd(0,h)/2
    dB = s.Matrix.hstack(dd(2,B),dd(3,B))

    def n(obj):
        return dd(1,obj)+h*dd(0,obj)/2-b1*dd(2,obj)-b2*dd(3,obj)
    K = (n(gamma)-gamma*dB-dB.T*gamma)/2
    DH = n(H)-dB.T*H-H*dB
    Dz = n(z)-dB.T*z
    symbols = list(base)+[q for row in first+list(second.values()) for q in row]
    exprs = [h,g,B,gamma,H,z,p,ss,K,DH,Dz,dB]+dg
    exprs += [m for row in ddg for m in row]
    exprs += [dd(j,x) for x in [H,z,p,K] for j in I]
    sizes = [e.shape if isinstance(e,s.MatrixBase) else None for e in exprs]
    items = [u for e in exprs for u in (list(e) if isinstance(e,s.MatrixBase) else [e])]
    fun = s.lambdify(symbols,items,modules=[{"Q": Q},"math"],cse=True,
                     printer=ExactPrinter())

    for trial in range(iters):
        args = [Q(3,2)+rand()**2,rand(),rand(),2+rand()**2,rand()/10,3+rand()**2]
        args += [rand() for _ in symbols[6:]]
        result = iter(fun(*args))
        mat = [s.Matrix(*sz,[next(result) for _ in range(sz[0]*sz[1])])
               if sz else next(result) for sz in sizes]
        h0,g0,B0,q,H0,z0,p0,s0,K0,DH0,Dz0,dB0 = mat[:12]
        g1 = mat[12:16]
        g2 = [mat[16+4*i:20+4*i] for i in I]
        q1 = [m[2:,2:] for m in g1]
        q2 = [[m[2:,2:] for m in row[2:]] for row in g2[2:]]
        rr = ricci(g0,g1,g2)
        rq = ricci(q,q1[2:],q2)
        qi = q.inv()
        L = s.Matrix([1,0,0,0])
        N = s.Matrix([h0/2,1,-B0[0],-B0[1]])
        assert L.dot(g0*N)==-1 and N.dot(g0*N)==0
        assert all(x.is_Rational for x in rr)

        Kg = (qi*rq).trace()/2
        theta = (qi*H0).trace()
        btrace = (qi*K0).trace()
        hk = (qi*H0*qi*K0).trace()
        zsq = z0.dot(qi*z0)
        radial = args[symbols.index(second[0,0][0])]/2
        defect = (qi*rr[2:,2:]).trace()/2 + L.dot(rr*N)
        assert radial == Kg-3*zsq-hk+theta*btrace-defect
    print("normal derivative identity on %d exact arbitrary nonvacuum two-jets" % iters)


from sympy.printing.pycode import PythonCodePrinter


class ExactPrinter(PythonCodePrinter):
    def _print_Rational(self, expr):
        return "Q(%d,%d)" % (expr.p,expr.q)


def inverse_graph():
    # Check the pull-back directly. gbar is in the (t,X,d) coordinates.
    fx, fy, fd, bx, by, u, v, h, c, z = s.symbols("fx fy fd bx by u v h c z")
    G = s.Matrix([[2, 1], [1, 3]])
    shift = s.Matrix([bx, by])
    g = s.zeros(4)
    g[0, 1] = g[1, 0] = -1
    g[1, 1] = h+shift.dot(G*shift)
    g[1, 2:] = (G*shift).T
    g[2:, 1] = G*shift
    g[2:, 2:] = G
    E = s.diag(G.inv(), 1)
    E0 = s.diag(s.Matrix([[3, -1], [-1, 4]]), 1)
    C = shift.col_join(s.zeros(1, 1))
    F = s.Matrix([fx, fy, fd])
    ft = h/2+C.dot(F)-F.dot(E*F)/2
    V = E*F-C
    J = s.Matrix([[ft, fx, fy, fd], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]])
    assert abs(J.det().coeff(fd)) == 1
    w = -s.Matrix([1, V[0], V[1], V[2]])
    assert ((J.T*g*J)*w-fd*s.Matrix([0, 0, 0, 1])).applyfunc(s.expand) == s.zeros(4, 1)
    assert s.expand(ft+V.dot(F)-h/2-F.dot(E*F)/2) == 0
    D = s.Matrix([u, v, z])
    phi = s.symbols("phi")
    LHS = c*phi-D.dot(E0*D)/2-ft+V.dot(D-F)+(D-F).dot(E*(D-F))/2
    RHS = c*phi-h/2+D.dot((E-E0)*D)/2-C.dot(D)
    assert s.expand(LHS-RHS) == 0
    for sign in [1, -1]:
        q, k, e = s.symbols("q k e", positive=True)
        # F=sign*q and k'=sign*c*k. e is |grad F|^2.
        assert s.simplify((c*q-e/2)/k-(sign*q)*sign*c/k+k*e/(2*k**2)) == 0
    print("inverse flux, transport, relative inequality and two orientations passed")


def singular():
    # Concentrate a fixed log increment into thinner and thinner strips.
    # At an atom, using the initial F as a test weight misses the jump.
    mass = 0.9
    for sign in [1, -1]:
        W0 = sign*1.5
        kplus = np.exp(sign*mass)
        for n in [10, 100, 1000, 10000]:
            delta = 1/n
            integral = delta*np.expm1(sign*mass)/(sign*mass)
            T0 = 1.4
            unconstrained = W0 + 0.09/(2*T0)
            plus = kplus*(W0 + 0.09/(2*(T0+integral)))
            assert np.sign(plus) == sign
            jump = sign*np.log(plus/unconstrained)
            assert abs(jump-mass) <= 0.2*delta
            assert abs(plus-unconstrained-kplus*unconstrained+unconstrained) <= delta
            assert abs(plus-unconstrained-abs(unconstrained)*mass) > 0.25
        # The normalized graph has no jump in the limit.
        assert abs(plus/kplus-unconstrained) < 5e-6
    print("atomic log increments and failure of naive linear increments passed")


if __name__ == "__main__":
    series_coefficients()
    distance()
    finite_tests()
    test_jets()
    inverse_graph()
    singular()
