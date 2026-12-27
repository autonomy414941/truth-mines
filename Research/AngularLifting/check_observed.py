"""Exact and numerical checks for observed.tex. Requires Python 3 and SymPy.
Finite tests cannot certify the path-lifting or evolution arguments.
"""
from itertools import product
from math import exp, sqrt, sin, cos
from random import Random
import sympy as S

u,v,x,z = xyz = S.symbols("u v x z",real=True)
R = range(4)


def ricci(g):
    inv = g.inv()
    def d(f,j):
        return S.diff(f,xyz[j])
    c = {(k,i,j):S.simplify(sum(inv[k,l]*(d(g[l,i],j)+d(g[l,j],i)
        -d(g[i,j],l)) for l in R)/2) for k,i,j in product(R,repeat=3)}
    return S.Matrix(4,4,lambda i,j:S.simplify(sum(
        d(c[k,i,j],k)-d(c[k,i,k],j)
        +sum(c[k,l,k]*c[l,i,j]-c[k,l,j]*c[l,i,k] for l in R)
          for k in R)))


def null_constraint():
    # Rosen plane vacuum wave attaining the largest length exponent.
    K = S.symbols("K", positive=True)
    h,f = S.symbols("h f",real=True)
    a = S.exp(-K*v)
    g = S.Matrix([[0,-a,0,0],[-a,0,0,0],[0,0,S.exp(2*h*K*v),0],
                  [0,0,0,S.exp(2*f*K*v)]])
    rr = ricci(g)
    assert S.simplify(rr[1,1]+K**2*(h*h+f*f+h+f)) == 0
    lam = (S.sqrt(2)-1)/2
    values = {h:lam,f:-S.Rational(1,2)}
    assert rr.subs(values).applyfunc(S.simplify)==S.zeros(4)
    T = (-(h+f)*K/2).subs(values)
    sig = ((h-f)*K/2).subs(values)
    assert S.simplify(T*T+sig**2-K*T)==0
    assert S.simplify(-T+sig-lam*K)==0
    assert S.simplify(2*lam*(1+S.sqrt(2)))==1
    print("Exact vacuum saturation of outgoing length exponent OK")


def contraction():
    # Nonconstant shifts. Compare metric Lie derivatives with divergence formula.
    A,B = u+x*v,z*u+x**2
    a = S.exp(u-v+x)
    G = S.Matrix([[1+x*x,x],[x,1]])*S.exp(2*u-v+x*z)
    b = S.Matrix([A,B])
    T = S.eye(4)
    T[2,0],T[3,0] = -A,-B
    g = T.T*S.diag(S.Matrix([[0,-a],[-a,0]]),G)*T
    for i,j,vec in [(0,1,S.Matrix([0,1,0,0])),(1,0,S.Matrix([1,0,A,B]))]:
        assert (g*vec+a*S.eye(4)[:,i]).applyfunc(S.simplify)==S.zeros(4,1)
    m = S.exp(2*u-v+x*z)
    dg = G.diff(u)+A*G.diff(x)+B*G.diff(z)
    db = b.jacobian([x,z])
    th = S.trace(G.inv()*(dg+G*db+db.T*G))/2
    assert S.simplify(m*th-m.diff(u)-(A*m).diff(x)-(B*m).diff(z))==0
    vel = S.symbols("w")
    Y = S.Matrix([-1,vel,0,0])
    assert S.simplify(Y.dot(g*Y)-b.dot(G*b)-2*a*vel)==0
    print("Optical gradients, density transport with divergence and signed lift speed OK")


def passage():
    # y=u*phi, Z=v+u*phi^2/2, Minkowski in the cover.
    J = S.Matrix([u,v+u*x**2/2,u*x,z]).jacobian(xyz)
    mink = S.Matrix([[0,-1,0,0],[-1,0,0,0],[0,0,1,0],[0,0,0,1]])
    metric = J.T*mink*J
    assert metric == S.Matrix([[0,-1,0,0],[-1,0,0,0],[0,0,u*u,0],[0,0,0,1]])
    assert ricci(metric)==S.zeros(4)
    for k in range(1,6):
        U = S.Rational(-1,10**k)
        ys = [U*n for n in range(-2*10**k,-10**k)]
        # The open cover can have many representatives of angle 0, at distinct v.
        assert len(set(-y*y/(2*U) for y in ys))==10**k
    print("Flat repeated passages, 10 to 100000 distinct crossings OK")


def slab_trials():
    rng = Random(2137)
    for trial in range(200):
        # Piecewise linear v, keeping each elementary step in one slab.
        N = 180
        w=14.85
        init=w
        loss=0.
        length=0.
        total={}
        for i in range(N):
            v1 = w+rng.uniform(-.6,.74)
            if int(v1)!=int(w):
                v1 = float(max(int(v1),int(w)))
            n = int(min(w,v1))
            a = exp(-.45*n)*rng.uniform(.4,2.5)
            B = max(0.,(w-v1)*N)+rng.uniform(.001,1.5)
            loss += B/N/(1+n)
            assert 1+v1 >= (1+init)*exp(-loss)-1.e-12
            length += sqrt(2*a*(B/N+v1-w)/N)
            total[n] = total.get(n,0.) + a/N
            w = v1
        cost=sum(sqrt(2*A*(1+2*(n+2)*loss)) for n,A in total.items())
        assert length <= cost+1.e-12
        # Verify choice of parameters for angular Morrey lift.
        K=(1+sqrt(2))*(1-rng.uniform(.0001,.998))
        lam=(sqrt(2)-1)*K/2
        beta=(1-2*lam)/6
        tau=1-3*beta
        zeta=(1+2*lam/tau)/2
        p=(2+tau*zeta/lam)/2
        assert p>2 and lam*p<tau*zeta
        # Spatial flux on a pair of differently tilted null fronts.
        ang=rng.uniform(.001,2.)
        p0,q0=rng.uniform(1.,20.),rng.uniform(1.,20.)
        dot=cos(ang)
        s2=(1-dot)**2+sin(ang)**2
        a=1/(p0*q0*(1-dot))
        assert abs(q0*s2/2-1/(a*p0)) < 1.e-12
    print("200 folded optical paths, exponent choices and angle flux OK")


if __name__ == "__main__":
    null_constraint()
    contraction()
    passage()
    slab_trials()
