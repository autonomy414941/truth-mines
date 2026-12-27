"""Periodic evanescent resonances and exponential costs in a local vacuum slab.

These tests concern the symbol and integrated rates, without positing
the existence of waves with the assigned amplitudes.
"""
import sympy as sp
from fractions import Fraction as Q
from itertools import product
from math import sqrt, hypot
from scipy.integrate import quad

def kasner():
    # theta, x, y, s, T. The last one is nonperiodic.
    u=sp.symbols('u',positive=True) # 1+s
    g=sp.diag(-u**(-2)+4,u**4,u**4,u**4,1)
    g[0,4]=g[4,0]=2
    G=g.inv()
    assert sp.factor(G[4,4])==1-4*u**2 or sp.expand(G[4,4])==1-4*u**2
    ax=range(5)
    def d(a,f):return sp.diff(f,u) if a==3 else 0
    C=[sp.Matrix(5,5,lambda a,b:sp.factor(sum(G[c,h]*(d(a,g[b,h])+
          d(b,g[a,h])-d(h,g[a,b]))/2 for h in ax))) for c in ax]
    Ric=sp.Matrix(5,5,lambda a,b:sp.factor(
      sum(d(c,C[c][a,b])-d(b,C[c][a,c]) for c in ax)+sum(
          C[c][c,h]*C[h][a,b]-C[c][b,h]*C[h][a,c] for c,h in product(ax,repeat=2))))
    assert Ric.is_zero_matrix
    assert all(A[:,4].is_zero_matrix for A in C)
    assert (u**4*G[:4,:4]-sp.diag(-u**6,1,1,1)).applyfunc(sp.expand).is_zero_matrix
    print("Kasner slab, Ricci, parallel T and quotient symbol OK")

def sub(u,v):
    return tuple(a-b for a,b in zip(u,v))
def dot(u,v):
    return sum(a*b for a,b in zip(u,v))
def tilt(k):
    return Q(dot(k[1:],k[1:]),k[0]**2)-1

def split(k):
    m=k[0]
    d=tilt(k)
    # Real target. A single lattice vector is rounded, preserving the sum.
    A=sqrt(1+float(d)/2)
    F=sqrt(float(d)/2)
    vx,vy=k[1]/m,k[2]/m
    L=((A*vx+F*vy)/(1+float(d)), (A*vy-F*vx)/(1+float(d)))
    W=(-L[1],L[0])
    p=(8*m,*(round(m*(8*A*z+F*w/2)) for z,w in zip(L,W)))
    r=sub(k,p)
    U=[Q(v,p[0]) for v in p[1:]]
    V=[Q(v,r[0]) for v in r[1:]]
    J=sub(U,V)
    L2=dot(J,J)
    t=dot(U,U)-dot(U,J)**2/L2-1
    S=p[0]*dot(U,J)
    B=r[0]*dot(V,J)
    assert S*B>0
    assert U[0]*J[1]-U[1]*J[0]>0
    h=S/(S+B)
    assert p[0]**2*(tilt(p)-t)==h*h*m*m*(d-t)
    assert r[0]**2*(tilt(r)-t)==(1-h)**2*m*m*(d-t)
    assert Q(49,100)<t/d<Q(51,100)
    assert Q(49,100)<h<Q(51,100)
    return p,r,t,h

def weight(k):
    return abs(k[0])*float(tilt(k))**1.5
def action(k,t):
    delta=float(tilt(k)-t)
    if delta<=0:
        return 0.
    # v=d-(d-t)y^2
    return abs(k[0])*delta**1.5*quad(
        lambda y:y*y*(1+float(tilt(k))-delta*y*y)**(-5/6)/3,0,1)[0]

def cascade(depth):
    k0=(10**8,10**8,10**6)
    queue=[(k0,0.01*weight(k0))]
    seen=set()
    print("level   nodes   min weight   min D/W   min surcharge/W")
    for l in range(depth):
        nxt=[]
        Wmin,Dmin,Lmin=1.e100,1.e100,1.e100
        for k,A in queue:
            assert k not in seen
            seen.add(k)
            p,r,t,h=split(k)
            W=weight(k)
            d=tilt(k)
            D=action(k,t)-action(p,t)-action(r,t)
            assert 0.03<D/W<0.045 and 0.004<A/W<0.02
            C=(A+D)/2
            for i in (p,r):
                assert 2.4<weight(i)/W<3.1
                assert 0.004<C/weight(i)<0.02
                nxt.append((i,C))
            cost=6*(C+action(p,t))+7*(C+action(r,t))
            R=tuple(6*i+7*j for i,j in zip(p,r))
            assert R[0]==-k[0]
            assert R[0]**2*(tilt(R)-t)==(7-h)**2*k[0]**2*(d-t)
            loss=action(R,t)-action(R,2*d)-cost
            assert loss/W>0.5
            Wmin,Dmin,Lmin=min(Wmin,W),min(Dmin,D/W),min(Lmin,loss/W)
        print(l,len(queue),f"{Wmin:.6g}",f"{Dmin:.8f}",f"{Lmin:.8f}")
        queue=nxt
if __name__=="__main__":
    kasner()
    cascade(11)
