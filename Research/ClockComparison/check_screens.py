"""Independent jet, profile and first-arrival checks for screens.tex.

Use Python 3, SymPy, NumPy and SciPy. Random checks use exact fractions.
The plane wave experiment is numerical. No claim about a global tube.
"""
from functools import lru_cache
from random import Random
import numpy as np
import sympy as s
from scipy.integrate import solve_ivp, quad
from scipy.special import expit

rng = Random(6236486)
Q = s.Rational
D = range(4)


def rand():
    return Q(rng.randrange(-6, 7),rng.randrange(1, 6))


def riemann(g, dg, dd):
    # Koszul formula with all indices lowered. Independent of the NU reduction.
    inv = g.inv()
    I = range(g.rows)

    @lru_cache(None)
    def kos(a,b):
        return s.Matrix([(dg[a][i,b]+dg[b][i,a]-dg[i][a,b])/2 for i in I])

    @lru_cache(None)
    def R(a,b,c,d):
        d2 = (dd[c][b][a,d]+dd[d][a][b,c]-dd[c][a][b,d]-dd[d][b][a,c])/2
        return d2+kos(a,d).dot(inv*kos(b,c))-kos(a,c).dot(inv*kos(b,d))

    return R


def matrix(z):
    H,x,y,a,b,c = z
    return H,s.Matrix([x,y]),s.Matrix([[a,b],[b,c]])


def fields(F,B,h,base=True):
    # g = S^t G S, G block diagonal, S is a shift matrix.
    G = s.zeros(4)
    G[0,0] = -F
    G[0,1] = G[1,0] = int(base)
    G[2:,2:] = h
    S = s.eye(4)*int(base)
    S[2:,0] = B
    return S,G


def jet():
    # Give F,B,gamma independent first and symmetric second derivatives at a point.
    z0 = [rand() for _ in range(3)]+[5,rand()/4,6]
    F,B,h = matrix(z0)
    z = [matrix([rand() for _ in range(6)]) for i in D]
    zz = [[None]*4 for i in D]
    for i in D:
        for j in range(i+1):
            zz[i][j]=zz[j][i]=matrix([rand() for _ in range(6)])
    S,G = fields(F,B,h)
    g = S.T*G*S
    inv = g.inv()
    dg,dd = [],[[None]*4 for i in D]
    for i in D:
        x,y = fields(*z[i],False)
        dg.append(x.T*G*S+S.T*y*S+S.T*G*x)
        for j in D:
            r,t = fields(*z[j],False)
            a,c = fields(*zz[i][j],False)
            dd[i][j]=(a.T*G*S+S.T*c*S+S.T*G*a+
                      x.T*t*S+x.T*G*r+r.T*y*S+S.T*y*r+r.T*G*x+S.T*t*x)
    R = riemann(g,dg,dd)
    Ric = s.Matrix(4,4,lambda b,d: sum(inv[a,c]*R(a,b,c,d) for a in D for c in D))
    C = R(2,3,2,3)/h.det()
    N = s.Matrix([1,F/2,-B[0],-B[1]])
    M = -zz[1][1][0]/2+Q(3,4)*z[1][1].dot(h*z[1][1])
    Z = (Ric*N)[1]-(h.inv()*Ric[2:,2:]).trace()/2
    assert M-C == Z
    # The Gauss identity includes both traceless second fundamental forms.
    Ra = riemann(h,[zz0[2] for zz0 in z[2:]],
                 [[zz[i][j][2] for j in (2,3)] for i in (2,3)])
    K = Ra(0,1,0,1)/h.det()
    chi = -h.inv()*z[1][2]/2
    bmat = s.Matrix.hstack(z[2][1],z[3][1])
    chip = h.inv()*(sum((N[i]*z[i][2] for i in D),s.zeros(2))-h*bmat-bmat.T*h)
    assert C == K+(chi.trace()*chip.trace()-(chi*chip).trace())/2
    # Arbitrary timelike angular drift. Check full Christoffel contraction.
    om = 1+abs(rand())
    V = s.Matrix([rand(),rand()])
    w = s.Matrix([1,(F-V.dot(h*V)-om**-2)/2,*(V-B)])
    assert w.dot(g*w)==-om**-2
    Gamm = sum(inv[0,i]*(dg[j][i,k]+dg[k][i,j]-dg[i][j,k])*w[j]*w[k]/2
               for i in D for j in D for k in D)
    assert -Gamm == -z[1][0]/2+V.dot(h*z[1][1])-V.dot(h*chi*V)
    return bool(Z),bool(chi*chip!=s.zeros(2))


def exact():
    x,eps,c,p,j=s.symbols("x e c p j",positive=True)
    r=1-x
    f=s.Function("f")(x)
    I=s.Function("I")(x)
    a=f*(1-I)
    beta=c*(a*f-r)
    H=1+c**2*(1-f**2)
    F=H+beta**2/a**2
    B=beta/a**2
    C=c**2*r**2*s.diff(f,x,2)/(a**2*f)
    M=-s.diff(F,x,2)/2+Q(3,4)*a**2*s.diff(B,x)**2
    sub={s.diff(I,x,2):-2*s.diff(f,x)/f**3,s.diff(I,x):1/f**2}
    assert s.factor((M-C).subs(sub,simultaneous=True))==0
    d=s.symbols("d")
    prof={f:1/s.sqrt(1+eps*(p-1)),I:x+eps*j,c**2:(1-d)*(1-eps)/eps}
    assert s.factor(H.subs(prof)-d-(1-d)*p/(1+eps*(p-1)))==0
    assert s.factor(beta.subs(prof).subs({p:0,j:r}))==0
    D,M=s.symbols("D M")
    F=1-2*M/(D-x)
    assert s.factor(-(s.diff(F,x)+2*F/(D-x))/2+(D-x-3*M)/(D-x)**2)==0
    print("plane wave master equation, prescribed profile, Schwarzschild: exact")


def ramp(s0,l,r):
    x=(s0-l)/(r-l)
    if x<=1e-8 or x>=1-1e-8:
        return np.array([float(x>0.5),0.,0.])
    f=expit(1/(1-x)-1/x)
    h=(1/x**2+1/(1-x)**2)/(r-l)
    hh=(-2/x**3+2/(1-x)**3)/(r-l)**2
    return np.array([f,f*(1-f)*h,f*(1-f)*(hh+(1-2*f)*h*h)])


def pulse(x):
    return np.array([1.,0.,0.])+4/3*ramp(x,.08,.24)-7/3*ramp(x,.42,.62)


def plane(e,d):
    z0=0.75
    c=np.sqrt((1-d)*(1-e)/e)
    def P(x):
        p,dp,ddp=pulse(x)
        z=1+e*(p-1)
        return -.5*e*ddp/z+.75*(e*dp/z)**2
    def rhs(x,y):
        f,l,a,h,b,u,j,v=y
        p=P(x)
        return (l,p*f,h,p*a,u,-p*b,v,-p*j)
    # f,a,b as in the paper. j is the solution for b with unit initial derivative.
    sol=solve_ivp(rhs,(0,z0),(1,0,1,-1,1,-1,0,1),rtol=1e-12,atol=1e-14,
                  method='DOP853',max_step=.001,dense_output=True)
    assert sol.success
    x=np.linspace(0,z0,1001)
    f,df,a,da,b,db,j,dj=sol.sol(x)
    beta=c*(f*a-(1-x))
    H=1+c*c*(1-f**2)
    err=np.max(np.abs(H-(d+(1-d)*np.array([pulse(v)[0]/(1+e*(pulse(v)[0]-1))
                                            for v in x]))))
    assert err<2e-8 and abs(beta[-1])<2e-9
    assert min(a)>0 and min(b)>0 and max(da)<0 and max(db)<0
    # The action from the central end to a neighbouring transverse endpoint
    # has Hessian diag(f(z0)/(f(z0)-a(z0)), (j(z0)+b(z0))/j(z0)).
    gap=min(f[-1]/(f[-1]-a[-1]),1+b[-1]/j[-1])-1
    assert gap>.2
    assert np.max(np.abs([P(xx) for xx in x]))*z0*z0 < np.pi**2
    def integrals(x):
        f,l,a,h,b,u,j,v=sol.sol(x)
        bs=c*((l*a+f*h+1)/a**2-2*(f*a-(1-x))*h/a**3)
        return (z0-x)*np.array([c*c*(1-x)**2*P(x)/a**2,.75*a*a*bs*bs])
    C,K=(quad(lambda x:integrals(x)[k],0,z0,points=[.08,.24,.42,.62],
              epsabs=1e-10,epsrel=1e-10)[0] for k in range(2))
    assert abs(C-K-(1-d)/2)<2e-9
    print(f"e={e:.1e} d={d:.1e} H(end)={H[-1]:.8f} C moment={C:.8f} "
          f"shift cost={K:.8f} first arrival gap={gap:.5f}")


if __name__=="__main__":
    results=[jet() for _ in range(48)]
    assert all(any(k) for k in zip(*results))
    print("48 unrestricted rational four-dimensional jets, including nonvacuum terms")
    exact()
    for e in [1e-3,1e-4,1e-5]:
        plane(e,1e-5)
