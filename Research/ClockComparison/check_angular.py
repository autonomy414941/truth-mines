"""Checks of angular.tex. The two optical functions are independently tilted."""
import numpy as np
import sympy as s
from scipy.special import roots_legendre


def quadrature(a, b, n=32):
    x,w = roots_legendre(n)
    return a + (b-a)*(.5+.5*x), w*(b-a)*.5


def atom():
    # Minkowski in cylindrical coordinates -2 dU dz + dr^2 + r^2 dy^2.
    # u levels are rays from (f,0,4+x) with radial slope k.
    # v levels are null hypersurfaces z=v+t(r-4)-t^2 U/2.
    u,v,x = s.symbols("u v x")
    f = u*(1+x/8)+x**2/10
    k = f.diff(x)
    t = s.Rational(3,10)-v/4+v**2/5
    z = (v+t*x-t**2*f/2)/(1-t*k/2)**2
    r = 4+x+z*k
    U = f+z*k**2/2
    a = 1+z*k.diff(x)
    def g(i,j):
        return r.diff(i)*r.diff(j)-U.diff(i)*z.diff(j)-U.diff(j)*z.diff(i)
    A = f.diff(u)*z.diff(v)
    b = (f.diff(u)*z.diff(x)-a*z*k.diff(u))/a**2
    sig = a*r
    K = -(r.diff(x)/a).diff(x)/sig
    kap = (sig.diff(u)+(b*sig).diff(x))/sig
    tau = sig.diff(v)/sig
    p = (A.diff(x)-a**2*b.diff(v))/(2*A)
    q = (A.diff(x)+a**2*b.diff(v))/(2*A)
    X,wx = quadrature(-1,1)
    Y,wy = quadrature(0,.5)
    Y = Y[:,None]

    def fn(expr):
        return s.lambdify((u,v,x),expr,modules="numpy",cse=True)

    errs = fn([g(u,u)-a**2*b**2,g(u,v)+A,g(u,x)+a**2*b,g(v,v),
               g(v,x),g(x,x)-a**2,
               (kap*sig).diff(v)-A*((q*r/a).diff(x)+(q*q/a**2-K)*sig),
               (K*sig).diff(v)-((p.diff(v)-tau*q)*r/a).diff(x)])
    for j in [.07,.41,.81]:
        assert max(np.max(np.abs(q)) for q in errs(j,Y,X))<3.e-12
    print("Independent tilted null foliations, six metric and two curvature identities")

    h = s.Rational(1,2)
    phi = (1-x**2)**3
    zz0,zz1 = z.subs(v,0),z.subs(v,h)
    weight = h/((zz1-zz0)*f.diff(u))
    primitive = h*(z-zz0)/(zz1-zz0)
    lhs = A*weight*phi*p*p*sig/a**2
    at = h*(phi*K+phi.diff(x)*p/a**2)*sig
    ends = weight*phi*kap*sig
    shift = (weight*phi).diff(x)*b.diff(v)*sig
    factor = (2*a.diff(v)*p/a-tau*(p+q))*sig/a**2
    short = fn([lhs,shift,factor*(primitive*phi).diff(x),factor*h*phi.diff(x)])
    boundary = fn([at,ends])
    largest = np.zeros(5)
    for j in [.07,.41,.81]:
        for point in [.01,.125,.32,.46]:
            values = np.zeros(4)
            for k0,(lo,hi) in enumerate([(0,point),(point,float(h))]):
                V,wv = quadrature(lo,hi)
                L,S,R,J = short(j,V[:,None],X)
                values += np.array([wv@L@wx,wv@S@wx,wv@(R-k0*J)@wx,0.])
            T = boundary(j,point,X)[0]@wx
            B = (boundary(j,.5,X)[1]-boundary(j,0,X)[1])@wx
            terms = np.array([-values[0],values[1],values[2],T,B])
            largest = np.maximum(largest,abs(terms))
            assert abs(terms.sum())<2.e-12
    assert largest.min()>1.e-6
    print("12 weighted identities with nonvanishing terms",largest)


def gauges():
    # A change of angular scale can make the two orders behave differently.
    u,v,y,e,L = s.symbols("u v y e L",positive=True)
    f = v+e*L**2*s.sin(v/L**2)*s.sin(y/L)
    m = 1+u*f.diff(y,2)
    def dx(t):
        return t.diff(y)/m
    def dv(t):
        return t.diff(v)-u*f.diff(v,y)*dx(t)
    def du(t):
        return t.diff(u)-f.diff(y)*dx(t)
    b,A = f.diff(y), f.diff(v)
    Z = f+u*b*b/2
    for t in [dx(Z)-b,dv(Z)-A,du(Z)+b*b/2,
              dx(A)-dv(b),dv(s.log(A)).diff(u)+dx(A)**2/A]:
        assert s.simplify(t)==0
    print("Flat optical relabeling and sign-definite commutator")
    for n in np.array([20,200,2000,20000]):
        h = n**(-.5)
        e = h**.75
        # h e^2 n^2 diverges, while e^2/h tends to zero.
        print(n, "q-energy scale",float(h*e**2*n**2), "amplitude cost",float(e**2/h))


if __name__=="__main__":
    atom()
    gauges()
