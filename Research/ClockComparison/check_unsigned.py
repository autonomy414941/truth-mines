"""Cross checks for unsigned.tex. No PDE or limit theorem is inferred by sampling."""
import numpy as np
import sympy as sp
from scipy.integrate import quad

rng=np.random.default_rng(431203)

def moving_volume():
    # Compare the radial identity and its weighted divergence with nonzero
    # angular variation of the physical depth of a moving graph.
    x,y,w,t=sp.symbols("x y w t")
    eps=sp.Rational(1,4)
    e=2+t*t
    k=3+t
    m=6+w*t+x*x+y*w+x*y*t
    h=w*(1+x*t+y+w*t)
    B=sp.Matrix([w*(y+t)+w*w*x,w*(x*t+y*y-w)])
    T=lambda f: sp.integrate(f,(w,0,w))
    U=T(m)/(e*eps)
    div=lambda V:V[0].diff(x)+V[1].diff(y)
    grad=lambda f:sp.Matrix([f.diff(x),f.diff(y)])
    c=h.diff(w)/2+m.diff(t)/m-div(m*B)/m+h*m.diff(w)/(2*m)+div(B)/2
    mc=sp.cancel(m*c)
    Q=T(mc+div(m*B)/2+B.dot(grad(m))/2)
    assert sp.simplify(m*h/2+T(m).diff(t)-Q)==0
    q=sp.sqrt(eps)*grad(U)
    alpha=e/(k*m)
    G=sp.Matrix([[2,1],[1,3]])
    C=B/(sp.sqrt(eps)*k)+alpha*G.inv()*q
    V=U.diff(t)/k+m*h/(2*eps*e*k)-B.dot(q)/(sp.sqrt(eps)*k)-alpha*(q.dot(G.inv()*q))/2
    J=sp.eye(4)
    J[0,0]=U.diff(w)
    J[0,1]=U.diff(t)
    J[0,2:]=grad(U).T
    J[1,1]=k
    J[2,2]=J[3,3]=1/sp.sqrt(eps)
    def met(a,h,b):
        K=sp.Matrix.hstack(sp.zeros(2,1),b,sp.eye(2))
        g=sp.zeros(4)
        g[0,1]=g[1,0]=-a
        g[1,1]=h
        return g+K.T*G*K
    E=J.T*met(alpha,2*alpha*V,C)*J-met(1,h,B)/eps
    for j in range(1,4):
        assert E.subs({t:1,x:2,y:-1,w:sp.Rational(1,j)})==sp.zeros(4)
    wbar=1+x*y+t*x**2
    ev=lambda f:f.subs(w,wbar)
    for z in (1,m):
        R=(z*m*B).applyfunc(T)
        # z(w) div(mB) integrated in radius differs from div(R) at the
        # moving graph by both the product term and the graph motion.
        b=sp.sympify(z)
        err=(b*ev(T(div(m*B)))).subs(w,wbar)-ev(T(b*div(m*B))) - ev(T(grad(b).dot(m*B)))
        assert sp.simplify(ev(b*T(div(m*B)))-div(ev(R))+ev(b*m*B).dot(grad(wbar))-err)==0
    print("volume depth, algebraic metric, varying graph and both weights")

def inverse_flux():
    for _ in range(125):
        alpha=float(np.exp(rng.normal()*.3))
        V=rng.normal()*8
        C=rng.normal(size=2)
        R=rng.normal(size=(2,2))
        G=R.T@R+.5*np.eye(2)
        n=np.sqrt(np.linalg.det(G))
        E=np.column_stack((np.zeros(2),C,np.eye(2)))
        g=E.T@G@E
        g[0,1]=g[1,0]=-alpha
        g[1,1]+=2*alpha*V
        X=rng.normal(size=2)
        d=np.exp(rng.normal())
        S=V+C@X-.5*alpha*(X@np.linalg.solve(G,X)+d*d)
        conormal=np.array([1,-S,-X[0],-X[1]])
        v=-np.linalg.solve(g,conormal)/d
        assert abs(v@g@v+1)<5.e-10
        rates=np.r_[alpha*np.linalg.solve(G,X)-C,alpha*d]
        assert np.allclose(n*alpha*d*np.r_[v[1:],1],n*np.r_[1,rates])
        assert np.isclose(S+rates@np.r_[X,d],V+.5*alpha*(X@np.linalg.solve(G,X)+d*d))
    print("125 signed inverse distance and velocity flux comparisons")

def wave():
    # Rosen wave with an alternating inner opening and changing screen area.
    # s=t+b sin(3t)/3. k=ds/dt. w=k U.
    for b in (.18,.63,.94):
        k=lambda t:1+b*np.cos(3*t)
        dk=lambda t:-3*b*np.sin(3*t)
        s=lambda t:t+b*np.sin(3*t)/3
        u=.42
        n=lambda a:np.cos(u*a)*np.cosh(u*a)
        dlog=lambda a:u*(np.tanh(u*a)-np.tan(u*a))
        for t in np.linspace(-2,2,25):
            c=lambda r:dk(r)/k(r)+k(r)*dlog(s(r))
            ei=np.exp(quad(c,0,t,epsabs=2.e-12,epsrel=2.e-12)[0])
            assert np.isclose(ei,n(s(t))*k(t)/k(0),rtol=5.e-12)
            z=s(t)
            rpp=.5*u*u*(-1/np.cos(u*z)**2+1/np.cosh(u*z)**2)+dlog(z)**2/4
            matrix_rate=2*(u*np.tan(u*z)+u*np.tanh(u*z))**2
            assert abs(-rpp-matrix_rate/8)<5.e-14
        for t0 in np.linspace(-2,-.2,9):
            a=s(t0)
            tt=s(np.linspace(.02,2,41))
            ratio=np.sin(u*(tt-a))*np.sinh(u*(tt-a))/(u*(tt-a))**2
            assert np.all((0<ratio)&(ratio<1))
            assert np.max(np.diff(ratio))<0.
    print("75 changing area and alternating sign checks with exact vacuum equality")
    print("1107 unequal-time optical determinants in the Rosen example")

def log_bounds():
    # Near a spatial boundary, concentration on a layer of width r is neutral
    # for the power two. A larger power loses control of the mass.
    ratios=[]
    for r in 2.**(-np.arange(2,21)):
        P=lambda v:max(0.,1-v/r)**2
        mass=quad(lambda z:(1-r*z)*P(r*z)**2,0,1)[0]*r
        norm=lambda a:quad(lambda z:(1-r*z)*(z*r)**a*4*(1-z)**2/r,0,1)[0]
        assert np.isclose(mass,r*(1/5-r/30))
        assert 1<mass/norm(2)<2
        ratios.append(mass/norm(3))
    assert ratios[-1]>1.e6
    # Square cutoffs and a moving upper cap.
    for M in np.geomspace(64,1.e10,10):
        for x in np.geomspace(1,M,240):
            b=min(1.,x-1)*min(1.,max(0,3-4*x/M))
            a=b*b/x
            da=-a/x+2*b/x*((1. if x<2 else 0.)+(-4/M if M/2<x<.75*M else 0.))
            assert abs(da)*x**1.5<8*np.sqrt(a)+1.e-9
    print("boundary layers and 2400 logarithmic test weights, larger exponent fails")

if __name__=="__main__":
    moving_volume()
    inverse_flux()
    wave()
    log_bounds()
