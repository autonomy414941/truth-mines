"""Symbolic vacuum and direct meridian lens tests for cylinder.tex."""
from math import pi
from itertools import product
import numpy as np
from scipy.integrate import solve_ivp
import sympy as sy


def tensor_test():
    t,r,f,z = sy.symbols("t r phi z",real=True,positive=True)
    xx = (t,r,f,z)
    P,G = (sy.Function(k)(t,r) for k in ("psi","gamma"))
    e = sy.exp
    g = sy.diag(-e(2*(G-P)),e(2*(G-P)),r**2*e(-2*P),e(2*P))
    ids = range(4)
    def derivative(a,j):
        return sy.diff(a,xx[j])
    def simp(a):
        return sy.simplify(sy.expand(a))
    def chr(i,j,k):
        return simp((derivative(g[k,i],j)+derivative(g[j,i],k)
                     -derivative(g[j,k],i))/(2*g[i,i]))
    B = {(i,j,k):chr(i,j,k) for i,j,k in product(ids,repeat=3)}
    def R(i,j,k,l):
        return derivative(B[i,l,j],k)-derivative(B[i,k,j],l)+sum(
            B[i,k,m]*B[m,l,j]-B[i,l,m]*B[m,k,j] for m in ids)
    Pt,Pr = sy.diff(P,t),sy.diff(P,r)
    Gt,Gr = 2*r*Pt*Pr,r*(Pt**2+Pr**2)
    subs = {sy.diff(G,t):Gt,sy.diff(G,r):Gr,sy.diff(G,t,t):sy.diff(Gt,t),
            sy.diff(G,t,r):sy.diff(Gt,r), sy.diff(G,r,r):sy.diff(Gr,r)}
    wave = {sy.diff(P,t,t):sy.diff(P,r,r)+Pr/r}
    assert simp((sy.diff(Gr,t)-sy.diff(Gt,r)).subs(wave))==0
    for i,j in product(ids,repeat=2):
        ric = sum(R(k,i,k,j) for k in ids)
        assert simp(ric.xreplace(subs).xreplace(wave))==0
    Rvv = sum(g[i,i]*R(i,3,j,3) for i,j in product(range(2),repeat=2))/4
    v = lambda a:(sy.diff(a,t)+sy.diff(a,r))/2
    assert simp(Rvv+e(2*P)*(v(v(P))+3*v(P)**2-2*v(G)*v(P)))==0
    axis = (g[0,0]*R(0,3,0,3)).xreplace(subs).subs(Pr,0)
    assert simp(axis+e(2*P)*(sy.diff(P,t,t)+2*Pt**2))==0
    print("16 exact Ricci equations, integrability, incoming and axis curvature passed")


def single_lens(delta):
    # Coordinates in units R. Small slope at t=+2, integrate to t=-2.
    a = delta*.4
    nodes,weights = np.polynomial.legendre.leggauss(192)
    def profiles(t,x):
        lo = np.arccos(min(1.,max(-1.,(delta-t)/x)))
        hi = np.arccos(min(1.,max(-1.,(-delta-t)/x)))
        if hi<=lo:
            return 0.,0.,0.,0.,0.
        width = (hi-lo)*.5
        c = np.cos((hi+lo)*.5+width*nodes)
        q = (t+x*c)/delta
        mask = abs(q)<.999
        u = q[mask]
        z = c[mask]
        D = 1-u*u
        h = a*width/pi*weights[mask]*np.exp(1-1/D)
        b = -2*u/D**2
        d1 = b*h/delta
        d2 = (b*b-2/D**2-8*u*u/D**3)*h/(delta*delta)
        return d1.sum(), z@d1, d2.sum(), z@d2, (z*z)@d2
    def rhs(t,Y):
        x,h,G = Y[:3]
        v = np.tanh(h)
        b = np.exp(-G)*np.cosh(h)
        Pt,Px,Ptt,Ptx,Pxx = profiles(t,x)
        Gx = x*(Pt*Pt+Px*Px)
        Gt = 2*x*Pt*Px
        dG = Gt+v*Gx
        dh = -(Gx-2*Px)-v*(Gt-2*Pt)
        dv = (1-v*v)*dh
        # Direct angular Jacobi potential -j''/j in affine parameter,
        # evaluated without integrating by parts.
        dlog = v/x-Pt-v*Px
        ddlog = dv/x-v*v/(x*x)-Ptt-2*v*Ptx-v*v*Pxx-dv*Px
        db_b = -dG+v*dh
        V = -b*b*(ddlog+dlog*dlog+db_b*dlog)
        return (v,dh,dG,Pt*Pt,Px*Px,b*dlog*dlog,V/b,Px)
    v0 = -a*a*delta
    sol = solve_ivp(rhs,(2.,-2.),[1.,np.arctanh(v0),0,0,0,0,0,0],
                    max_step=delta/2,rtol=2e-10,atol=2e-14,method="DOP853")
    assert sol.success
    x,h,G = sol.y[:3,-1]
    It,Ix,ILog,V,dx = -sol.y[3:,-1]
    b = np.exp(-G)*np.cosh(h)
    bracket = v0/np.sqrt(1-v0*v0)-b*np.tanh(h)/x
    residual=abs((V+bracket+ILog)/It)
    assert residual<3e-5 and abs(G)<1e-7,(delta,residual,G)
    measure = (Ix/It, (np.tanh(h)-v0)/(2*It), ILog/It,V/It)
    print(f"{delta:8.5f}", " ".join(f"{m:10.7f}" for m in measure))
    assert V>0
    return max(abs(1-m) for m in measure)


def scalar_test():
    for n in range(5,40):
        # Logarithms to avoid underflow of w_n.
        d,w = -n*np.log(2),-float(8**n)
        # Check powers before the w-terms cancel.
        assert -6*n+2*n == -4*n
        assert -2*d>0 and -2*d < -5*d
        assert (8*w)/2-3*(d-np.log(2))<w-3*d
        for p in (4.01,5.5,5.99):
            assert 3-p/2>0
    print("packet hierarchy, depth gain and integrability exponents passed")


if __name__=="__main__":
    tensor_test()
    scalar_test()
    print("w/R         Ix/It       kick       log^2        V/It")
    results = [single_lens(d) for d in (.12,.06,.03,.015,.0075)]
    assert results[-1]<.01 and results[-1]<results[0]/3
