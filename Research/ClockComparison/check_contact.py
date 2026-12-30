"""Symbolic and integral checks of the graph transport law in contact.tex."""
import sympy as sp
import numpy as np
from scipy.integrate import quad

def scalar():
    # The principal divergence, varied at a Lorentz matrix with mixed entries.
    x=sp.symbols("t y1 y2 y3")
    n=4
    g0=sp.Matrix([[-2,1,-1,0],[1,4,0,2],[-1,0,2,0],[0,2,0,3]])
    I=g0.inv()
    h=sp.Matrix(n,n,lambda i,j: sum((min(i,j)+2*a+1)*(max(i,j)+1-b)*x[a]*x[b]
                                   for a in range(n) for b in range(n)))
    def d(i,u):
        return sp.diff(u,x[i])
    def G(k,i,j):
        return sum(I[k,l]*(d(i,h[j,l])+d(j,h[i,l])-d(l,h[i,j]))/2 for l in range(n))
    r=sum(I[i,j]*(d(k,G(k,i,j))-d(j,G(k,i,k)))
          for i in range(n) for j in range(n) for k in range(n))
    dB=sp.trace(I*h)*I-I*h*I
    assert r!=0
    assert sp.simplify(r+sum(d(a,d(b,dB[a,b])) for a in range(n) for b in range(n)))==0
    print("linear scalar principal term at mixed Lorentz matrix",r)

def radial():
    # Divergence law in curvilinear label coordinates. General density B.
    t,w,s,x=sp.symbols("t w s x")
    f=s*s+x**2+s*x
    y=[s,x]
    old=[t,s,x]
    k=2+s*s+t**2
    l=sp.Matrix([-1,*[f.diff(v) for v in y]])
    B=sp.Matrix([[2*t+s*x,t*t-x,s+3*x],[t*t-x,3+x**3,s*t],[s+3*x,s*t,5+t*x]])
    A=sp.Matrix([sum(B[i,j].diff(old[j]) for j in range(3)) for i in range(3)])
    def tr(z):
        return z.subs(t,f-w)
    def div(v,u):
        return sum(a.diff(b) for a,b in zip(v,u))
    def eval0(z):
        assert sp.cancel(z)==0
    H=tr(-(l.T*B*l)[0])
    M=tr((B*l)[1:,:])
    D=tr((l.T*A)[0])
    R=tr(sum(B[i+1,j+1]*f.diff(y[i],y[j]) for i in range(2) for j in range(2)))
    kval=tr(k)
    eval0(sp.diff(D/kval,w)+div(tr((A/k)[1:,:]),y)-tr(div(A/k,old)))
    extra=(-H*kval.diff(w)+sum(M[i]*kval.diff(y[i]) for i in range(2)))/kval**2
    eval0(sp.diff(H/kval,w)+D/kval-div(M/kval,y)+R/kval-extra)
    print("both weighted radial identities at a non-affine roof")

def counterexample():
    w,v,b=sp.symbols("w v b",positive=True)
    q=[w,v]
    g=sp.Matrix([[0,-1],[-1,w**b]])
    I=g.inv()
    def G(k,i,j):
        return sum(I[k,a]*(g[a,j].diff(q[i])+g[a,i].diff(q[j])-g[i,j].diff(q[a]))/2
                   for a in range(2))
    R=sum(I[i,j]*(G(k,i,j).diff(q[k])-G(k,i,k).diff(q[j])+
                   sum(G(k,a,k)*G(a,i,j)-G(k,a,j)*G(a,i,k) for a in range(2)))
          for i in range(2) for j in range(2) for k in range(2))
    assert sp.simplify(R-b*(b-1)*w**(b-2))==0
    beta=.71
    eps=np.logspace(-3,-31,16)
    # Absolute integral of scalar curvature on [eps,1/2].
    mass=beta*(eps**(beta-1)-.5**(beta-1))
    depth=2*eps**(1-beta)/(1-beta)
    assert np.all(np.diff(mass)>0) and depth[-1]<1.e-8
    assert abs(depth[-1]*mass[-1]-2*beta/(1-beta))<1.e-7
    print("vanishing accessible interval and divergent scalar mass",depth[-1],mass[-1])

def moving():
    for w in np.geomspace(.0001,.9,12):
        for order in range(1,7):
            # W=1 reference height, A(s)=s^order.
            avg=quad(lambda t:t**order,0,w)[0]/w
            dual=1-quad(lambda t:min(1,t/w)*order*t**(order-1),0,1,points=[w])[0]
            assert abs(avg-dual)<2.e-13
    # Sign-changing transverse coefficient in a flat product.
    # Start with -2dW dV. W=w exp(c cos(v)), V=integral exp(-c cos(v))dv.
    for c in np.linspace(.1,4.,25):
        a,b=-1.4,5.2
        inc=quad(lambda s:c*np.sin(s),a,b)[0]
        assert abs(inc-c*(np.cos(a)-np.cos(b)))<1.e-12
        for r in np.geomspace(1.e-11,1.e-5,17):
            d=r*np.exp(-inc)
            assert abs(np.log(r)-np.log(d)-inc)<1.e-12
    print("72 variable-depth averages and 425 sign-changing flat returns")

if __name__=="__main__":
    scalar()
    radial()
    counterexample()
    moving()
