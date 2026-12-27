"""Independent checks for suspension.tex. Needs Python 3 and SymPy.

Arbitrary jets are not assumed vacuum. These tests only concern the
formulas and model calculations. They cannot certify the regularity,
transport or uniqueness arguments.
"""
from itertools import product
from random import Random
import math
import sympy as s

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
        H1,z1,p1,K1 = [mat[32+4*i:36+4*i] for i in I]
        q1 = [m[2:,2:] for m in g1]
        q2 = [[m[2:,2:] for m in row[2:]] for row in g2[2:]]
        rr = ricci(g0,g1,g2)
        rq = ricci(q,q1[2:],q2)
        qi = q.inv()
        L = s.Matrix([1,0,0,0])
        N = s.Matrix([h0/2,1,-B0[0],-B0[1]])
        assert L.dot(g0*N)==-1 and N.dot(g0*N)==0
        assert all(x.is_Rational for x in rr)
        e = (qi*H0).trace()
        b = (qi*K0).trace()

        def trace_d(T,dT,i):
            return (qi*dT[i]-qi*q1[i]*qi*T).trace()

        def dn(T,dT):
            return sum(N[i]*trace_d(T,dT,i) for i in I)
        connex = [s.Matrix(2,2,lambda j,k:sum(qi[k,l]*(
            q1[2+i][j,l]+q1[2+j][i,l]-q1[2+l][i,j])/2 for l in A)) for i in A]

        def grad(T,dT):
            return s.Matrix([trace_d(T,dT,j+2) for j in A])

        def div(T,dT):
            return s.Matrix([sum(qi[i,k]*(dT[i+2]-connex[i]*T-T*connex[i].T)[k,j]
                       for i,k in pairs) for j in A])

        def cov(z,dz):
            return s.Matrix.vstack(*[(dz[i+2]-connex[i]*z).T for i in A])
        zD, pD = cov(z0,z1), cov(p0,p1)
        zz, zp = z0.dot(qi*z0), z0.dot(qi*p0)
        hk = (qi*H0*qi*K0).trace()
        # Six projections exhaust all ten independent components.
        assert L.dot(rr*L) == -trace_d(H0,H1,0)-(qi*H0*qi*H0).trace()
        assert (rr*L)[2:,0] == div(H0,H1)-grad(H0,H1)-z1[0]-e*z0
        assert (rr*N)[2:,0] == div(K0,K1)-grad(K0,K1)+b*z0+Dz0 \
            - s.Matrix([args[symbols.index(second[0,i+2][0])]/2 for i in A])+H0*qi*p0
        assert N.dot(rr*N) == -dn(K0,K1)+s0*b-(qi*K0*qi*K0).trace() \
            - (qi*pD).trace()+2*zp
        assert L.dot(rr*N) == -args[symbols.index(second[0,0][0])]/2 \
            -trace_d(K0,K1,0)-(qi*zD).trace()-2*zz-hk
        common = H0*qi*K0+K0*qi*H0-(e*K0+b*H0)/2
        FM = -rq/2+z0*z0.T-(zD+zD.T)/2
        FP = FM+zD+zD.T
        assert rr[2:,2:]/2 == DH0+s0*H0-FP-common
        assert rr[2:,2:]/2 == K1[0]-FM-common
        assert trace_d(K0,K1,0)+e*b == (qi*(rr[2:,2:]/2+FM)).trace()
        k2 = (qi*K0*qi*K0).trace()
        dk2 = 2*((qi*K1[0]-qi*q1[0]*qi*K0)*qi*K0).trace()
        assert dk2+e*k2 == 2*(qi*K0*qi*(FM+rr[2:,2:]/2)).trace()-b*hk
    print(iters,"arbitrary rational two-jets: all ten Ricci components, both screen "
          "transports, trace and norm identities")


from sympy.printing.pycode import PythonCodePrinter


class ExactPrinter(PythonCodePrinter):
    def _print_Rational(self, expr):
        return "Q(%d,%d)" % (expr.p,expr.q)


def normalization():
    """Nonperiodic translations x->x+sqrt(2) and a nonuniform return clock."""
    v,x,k,n,e = s.symbols("v x k n e", positive=True)
    F = v + e*s.sin(2*s.pi*(x+n*v))/(2*s.pi*n)
    p = F.diff(v)
    f = 1/(k*p)
    rate = k*p+p.diff(v)/p
    z = k*F.diff(x)+p.diff(x)/p
    assert s.simplify(f.diff(v)+f*rate-1)==0
    assert s.simplify(z.diff(v)-rate.diff(x))==0
    sigma = k*(F-F.subs(v,0))
    assert s.simplify(sigma.diff(v)-1/f)==0
    assert s.simplify(sigma.diff(x)-z+z.subs(v,0)
                      -f.diff(x)/f+(f.diff(x)/f).subs(v,0))==0
    # Choose k giving isolated zeros of the nonnegative surface coefficient.
    # The rate is tested on the limiting face, without asserting h>0
    # off that face in this particular zero-rate normalization.
    root = (1-s.sqrt(1+8*e**2))/(2*e)
    t = s.symbols("t", positive=True)
    expr = (1-t*t)/(1+e*t)**4
    assert s.simplify(expr.diff(t).subs(t,root))==0
    e0, n0 = 0.3, math.sqrt(2)
    c = float(root.subs(e,e0))
    k0 = 2*math.pi*n0*e0*math.sqrt(1-c*c)/(1+e0*c)**2
    def rate_f(v0,x0):
        a = 2*math.pi*(x0+n0*v0)
        p0 = 1+e0*math.cos(a)
        return k0*p0-2*math.pi*n0*e0*math.sin(a)/p0
    assert abs(rate_f(0,math.acos(c)/(2*math.pi)))<2e-13
    for i in range(301):
        a, b = 5*i/319, i/301
        assert rate_f(a,b)>=-1e-13
        assert abs(rate_f(a+1,b)-rate_f(a,b+n0))<3e-12
        # Exact ancient solution for the positive normalization.
        delta = 30
        angle = lambda t0: 2*math.pi*(b+n0*t0)
        pp = lambda t0: 1+e0*math.cos(angle(t0))
        FF = lambda t0: t0+e0*math.sin(angle(t0))/(2*math.pi*n0)
        expo = lambda t0: math.exp(-k0*(FF(a)-FF(t0)))*pp(t0)/pp(a)
        assert abs(expo(a-delta)) < 1e-36
        assert abs((1-math.exp(-k0*(FF(a)-FF(a-delta))))/(k0*pp(a))
                   -1/(k0*pp(a))) < 1e-15
    print("generator normalization, zero-rate points and 301 irrational returns")


def radial_checks():
    # Jacobian for the logarithmic flow and triangular interpolation.
    u,b,s0,d,y = s.symbols("u b s d y")
    assert s.expand(-(u-s0)+(b-u*d)+u*d-(b+s0-u))==0
    i,j = s.symbols("i j", integer=True, nonnegative=True)
    for j0 in range(1,32):
        for l0 in range(21):
            M = 2+(j0+1)*l0
            assert Q(j0,j0+1)+Q(l0,M)<1
    for i0 in range(3):
        assert Q(1,2)+Q(i0,10)<1
        assert 8-(i0+1)+(2-8)/2>0
    # Correct direction of the determinant and length estimates.
    a,c,t = s.symbols("a c t", positive=True)
    R = 1-s.log(t)
    speed = -2/(c*t*t*R**2)+c*t*t*R**2/(c*t*t*R**2)**2
    assert s.simplify(speed+(-s.log(R)/s.sqrt(c)).diff(t)**2)==0
    integral = s.integrate((1-t+t*a)**3,(t,0,1))
    assert s.expand(integral-a**3/4-(1+a+a*a)/4)==0
    # The uniform angular bound matters to the last length test:
    # at a power strictly above two, the same integral need not diverge.
    def tail(power,R0,R1):
        if power==2:
            return math.log(R1/R0)
        p0 = 1-power/2
        return (R1**p0-R0**p0)/p0
    assert 60<tail(2,2,1e30)<70
    assert tail(2.2,2,1e30)<10
    print("log-volume Jacobian, mixed interpolation margins, area and length thresholds")


if __name__=="__main__":
    test_jets(100)
    normalization()
    radial_checks()
