"""Checks for vertex.tex. Pure Python 3 with SymPy.

Use arbitrary two-jets of a metric at a round shear-free characteristic
slice. No field equations are used to determine the transversal jets.
These checks test formulas and examples, not the analytical steps.
"""
from itertools import product
from random import Random
import sympy as s

Q = s.Rational
rng = Random(62941)
I, A = range(4), range(2)


def rand():
    return Q(rng.randint(-9, 9), rng.randint(1, 6))


def ricci(g, dg, ddg):
    ig = g.inv()
    lo = {(i,j):s.Matrix([(dg[i][j,k]+dg[j][i,k]-dg[k][i,j])/2 for k in I])
          for i,j in product(I,I)}
    up = {ij:ig*val for ij,val in lo.items()}

    def R(i,j,k,l):
        return ((ddg[i][k][j,l]-ddg[j][k][i,l]-ddg[i][l][j,k]+ddg[j][l][i,k])/2
                -up[i,l].dot(lo[j,k])+up[j,l].dot(lo[i,k]))
    return s.Matrix(4,4,lambda j,k:sum(ig[i,l]*R(i,j,k,l)
                                     for i,l in product(I,I) if ig[i,l]))


def screen_jets():
    # r,v,x^1,x^2. Use a stereographic round chart with q(0)=I, Dq(0)=0.
    r,v,x,y = s.symbols("r v x y")
    X = [r,v,x,y]
    h,b,c,m,n,k = s.symbols("h b c m n k")
    base = [h,b,c,m,n,k]
    B = s.Matrix([b,c])
    q = s.eye(2)/(1+(x*x+y*y)/4)**2 + v*s.Matrix([[m,n],[n,k]])
    gam = r**2*q
    g = s.zeros(4)
    g[0,1]=g[1,0]=1
    g[1,1]=h+B.dot(gam*B)
    g[1,2:]=(gam*B).T
    g[2:,1]=gam*B
    g[2:,2:]=gam
    d = [s.symbols("d%d_0:6" % i) for i in I]
    dd = {(i,j):s.symbols("dd%d%d_0:6" % (i,j)) for i,j in product(I,I) if i<=j}

    def diff(f,i):
        kv = list(zip(base,d[i]))
        kv += [(a,b1) for j in I for a,b1 in zip(d[j],dd[min(i,j),max(i,j)])]
        return f.diff(X[i])+sum(b1*f.diff(a) for a,b1 in kv if a in f.free_symbols)
    dg = [g.applyfunc(lambda f:diff(f,i)) for i in I]
    ddg = [m1.applyfunc(lambda f:diff(f,i)) for i in I for m1 in dg]
    arr = [e.subs({x:0,y:0,v:0}) for M in [g]+dg+ddg for e in M]
    args=[r]+base+[u for row in d+list(dd.values()) for u in row]

    def sub(z):
        return z.xreplace(vals)

    for _ in range(32):
        vals={k1:rand() for k1 in args}
        R=vals[r]=1+vals[r]**2
        mats=[s.Matrix(4,4,[sub(z) for z in arr[i:i+16]]) for i in range(0,len(arr),16)]
        rr=ricci(mats[0],mats[1:5],[mats[5+4*i:9+4*i] for i in I])
        z=R**2*s.Matrix(d[0][1:3]).applyfunc(sub)/2
        zr=2*z/R+R**2*s.Matrix(dd[0,0][1:3]).applyfunc(sub)/2
        divz=R**2*sub(dd[0,2][1]+dd[0,3][2])/2
        a=sub((m+k)/2-d[2][1]-d[3][2])
        ar=sub((d[0][3]+d[0][5])/2-dd[0,2][1]-dd[0,3][2])
        u=R*a-vals[h]
        ur=a+R*ar-sub(d[0][0])
        assert rr[0,0]==0
        assert rr[2:,0]==zr+2*z/R
        assert rr[2:,2:].trace()==2*(1-divz-z.dot(z)-u-R*ur)
    print("32 rational nonsymmetric jets, direct Ricci projections including q_v and q_rv")


def modes():
    r,m,d,A2 = s.symbols("r m d A2",positive=True)
    u=1-2*m/r+d/r**2+A2/(3*r**4)
    assert s.simplify((r*u).diff(r)-(1-d/r**2-A2/r**4))==0
    # The sign of the 1/3 term is decisive compared with the spin twisting cost.
    assert s.limit(r**4*(u-A2/(4*r**4)),r,0)==A2/12
    # Dipole cannot satisfy the inequality. Smooth localized scalar test
    # times the two parallel Euclidean spinors, integrated in x=cos(theta).
    x=s.symbols("x",real=True)
    f=1-x
    lhs=s.integrate((-2*x/r)*f**2-(1-x**2)*f.diff(x)**2,(x,-1,1))
    assert s.simplify(lhs-(Q(8,3)/r-Q(4,3)))==0
    # Nonnegative mass density with a zero, m=1+x. Delta(-x)=2x.
    # With f=x we have Delta f=2(1-m). For lambda<=1/e the bracket is <=-1.
    assert s.diff((1-x*x)*s.diff(x,x),x)==2*(1-(1+x))
    # The limiting spinor trace map is invertible for every positive boost.
    a,b=s.symbols("a b", positive=True)
    trace=s.diag(a**(-Q(1,2)),a**Q(1,2))
    assert trace.det()==1
    assert s.simplify(2*trace[0,0]/r/(2/(a*r))-trace[1,1])==0
    # Spatial projection of an arbitrary boosted outward normal.
    for i in range(1,150):
        aa=Q(i,13)
        bb=Q(i*i+2,9)
        c=(aa+1/aa)/2
        t=(bb+1/bb)/2
        v=(bb-1/bb)/2
        assert t*t-v*v*(1-1/c**2)>=1
    print("terminal coefficients, dipole exclusion, nonconstant trapped graph,"
          " equality traces and 149 boost tests")


if __name__=="__main__":
    modes()
    screen_jets()
