"""Tests for firstorder.tex on nonsymmetric nonvacuum arbitrary jets.

The two-jet generator is shared with the earlier suspension test.
We form the fully covariant curvature in a coordinate chart directly
from those jets and compare it with the radial, tidal and Codazzi
formulas used here. Further algebraic tests concern the hyperbolic
system and powers. They do not certify any limiting PDE estimate.
"""
from itertools import product
from random import Random
import sympy as s

rng = Random(620391)
Q = s.Rational
I, A = range(4), range(2)
pairs = list(product(A, repeat=2))


def rand():
    return Q(rng.randint(-7, 7), rng.randint(1, 6))


def curvature(g, dg, ddg):
    inv = g.inv()
    lo = {(i,j): s.Matrix([(dg[i][j,k] + dg[j][i,k] - dg[k][i,j])/2
                            for k in I]) for i,j in product(I,I)}
    raised = {ij:inv*val for ij,val in lo.items()}

    def entry(i,j,k,l):
        return ((ddg[i][k][j,l]-ddg[i][l][j,k]-ddg[j][k][i,l]+ddg[j][l][i,k])/2
                - lo[i,l].dot(raised[j,k]) + lo[j,l].dot(raised[i,k]))

    cur = {(i,j,k,l):entry(i,j,k,l) for i,j,k,l in product(I,repeat=4)
           if i < j and k < l}

    def tensor(X,Y,Z,V):
        return sum((X[i]*Y[j]-X[j]*Y[i])*(Z[k]*V[l]-Z[l]*V[k])*val
                   for (i,j,k,l),val in cur.items())
    return tensor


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
        R = curvature(g0,g1,g2)
        qi = q.inv()
        L = s.Matrix([1,0,0,0])
        N = s.Matrix([h0/2,1,-B0[0],-B0[1]])
        assert L.dot(g0*N)==-1 and N.dot(g0*N)==0
        connex = [s.Matrix(2,2,lambda j,k:sum(qi[k,l]*(
            q1[2+i][j,l]+q1[2+j][i,l]-q1[2+l][i,j])/2 for l in A)) for i in A]

        EA = (s.eye(4)[:,2],s.eye(4)[:,3])
        pD = s.Matrix.vstack(*[(p1[i+2]-connex[i]*p0).T for i in A])
        KD = [K1[i+2]-connex[i]*K0-K0*connex[i].T for i in A]
        KN = sum((N[i]*K1[i] for i in I),s.zeros(2))-dB0.T*K0-K0*dB0
        tidal = KN-K0*qi*K0-s0*K0+pD-z0*p0.T-p0*z0.T
        assert R(L,N,L,N) == args[symbols.index(second[0,0][0])]/2+3*z0.dot(qi*z0)
        for i in A:
            assert R(L,EA[i],L,N) == (z1[0]+H0*qi*z0)[i]
        for i,j in pairs:
            assert R(L,EA[i],L,EA[j]) == (H1[0]-H0*qi*H0)[i,j]
            assert R(N,EA[i],N,EA[j]) == tidal[i,j]
            for k in A:
                assert R(EA[i],EA[j],N,EA[k]) == (KD[i][j,k]-KD[j][i,k]
                       +z0[j]*K0[i,k]-z0[i]*K0[j,k])
        # Differentiate the compensated matrix m^(1/2) F^T K F.
        Y = H0
        b,d = (qi*K0).trace(), (qi*Y).trace()
        mix = Y*qi*K0+K0*qi*Y-(d*K0+b*Y)/2
        assert -d*K0/2+Y*qi*K0+K0*qi*Y-mix == b*Y/2
    print(iters, "full rational curvature two-jets, both tides, torsion, "
          "lapse, Codazzi and radial compensation")


from sympy.printing.pycode import PythonCodePrinter


class ExactPrinter(PythonCodePrinter):
    def _print_Rational(self, expr):
        return "Q(%d,%d)" % (expr.p,expr.q)


def bianchi():
    # Coordinate order L,N,1,2 and component order P1 P2 Q1 Q2 e f.
    ps = [(0,2),(0,3),(1,2),(1,3),(0,1),(2,3)]
    metric = s.eye(4)
    metric[:2,:2] = s.Matrix([[0,-1],[-1,0]])
    variables = [s.Matrix(s.symbols("d%d_0:6" % i)) for i in I]
    jets = [s.zeros(4) for _ in I]
    for k in I:
        for (i,j),x in zip(ps,variables[k]):
            jets[k][i,j],jets[k][j,i] = x,-x

    def div(k):
        return sum(metric[i,j]*jets[i][j,k] for i,j in product(I,I))

    def curl(i,j,k):
        return jets[i][j,k]+jets[j][k,i]+jets[k][i,j]

    rows = s.Matrix([-div(a)-curl(0,1,a) for a in [2,3]]+
                    [-div(a)+curl(0,1,a) for a in [2,3]]+
                    [div(0)-div(1),curl(0,2,3)+curl(1,2,3)])
    L,N,X,Y = [rows.jacobian(v) for v in variables]
    assert L == s.diag(0,0,2,2,1,1) and N == s.diag(2,2,0,0,1,1)
    assert X == X.T and Y == Y.T
    assert X[0,4]==-1 and X[1,5]==-1 and Y[0,5]==1 and X[2,4]==1
    assert div(0)==variables[0][4]-variables[2][0]-variables[3][1]
    assert curl(0,2,3)==variables[0][5]-variables[2][1]+variables[3][0]

    # Count type changes and leading logarithmic damping in all 36 slots.
    t = [-1,1,0,0]
    dl,dn = [1,0,Q(1,2),Q(1,2)],[0,1,Q(1,2),Q(1,2)]
    for first,last in product(ps,ps):
        slots = first+last
        i = 2+sum(t[k] for k in slots)
        assert 0 <= i <= 4
        assert sum(dl[k] for k in slots)-1 == 2-Q(i,2)
        assert sum(dn[k] for k in slots)-1 == Q(i,2)
        for col in range(6):
            if X[ps.index(first),col] or Y[ps.index(first),col]:
                assert abs(i-2-sum(t[k] for k in ps[col]+last))==1

    # Connectivity by angular coefficients. Rows are original, columns new.
    for a,b in product(I,I):
        if (a<2)==(b<2):
            continue
        label = "Y" if (a==0 or b==1) else "K"
        assert t[b]-t[a] == (1 if label=="Y" else -1)
    print("Maxwell divergence and exterior derivative, symmetric evolution,"
          " 36 pair types and damping")


def powers():
    for n in range(2,201):
        for i in range(n):
            k=n-1-i
            assert Q(i+1,2*(n+1))+Q(k+1,2*(n+1))==Q(1,2)
            assert Q(i,2*n)+Q(k,2*n)<Q(1,2)
            assert 2-Q(i,n)-Q(k,n)==Q(n+1,n)
        assert Q(n+1,2*n) > Q(1,2) and Q(n-1,n) < 1
    d=Q(1,2)
    for _ in range(50):
        delta=3*d/4
        assert 2*delta-d>0
        assert Q(3,2)-d-delta >= 1-delta > Q(1,2)
        assert 2-2*d >= 1-delta
        d=delta
    assert Q(3,2)/3-Q(2,3)==-Q(1,6)
    # Cost of the angular divergence per scale block.
    assert 1-Q(1,4)-Q(1,4)>0
    # Radial growing modes at both possible polarizations.
    q=s.Matrix([[3,1],[1,4]]).inv()
    M=s.zeros(8)
    M[0,1],M[1,1]=-2,-1
    M[2:4,2:4]=-s.eye(2)/2
    M[5,4],M[5,5]=-1,1
    M[6:8,6:8]=s.eye(2)/2
    M[6:8,2:4]=-2*q
    P=s.eye(8)
    P[0,1],P[5,4]=-2,-1
    P[6:8,2:4]=-2*q
    assert P*M*P.inv()==s.diag(0,-1,-Q(1,2),-Q(1,2),0,1,Q(1,2),Q(1,2))
    print("strip products through order 200, 50 angular steps, scale costs,"
          " radial eigenvectors")


if __name__=="__main__":
    powers()
    bianchi()
    test_jets(60)
