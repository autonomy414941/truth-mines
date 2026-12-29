"""Model tests for firstescape.tex. These do not assume a spacetime extension theorem."""
import math
import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.optimize import minimize_scalar


def flat_clock():
    # Test in a deleted flat slab from t=-1 up to t=0.
    # b(x)=beta |x|^2 on R^3. The maximizing x is radial.
    for beta in (.015, .24, .49):
        for t in (.04, .5, 1):
            for r in (0., .1, 1., 5.):
                def clock(x):
                    return beta*x*x+math.sqrt(max(0., t*t-(r-x)**2))
                arg = minimize_scalar(lambda x:-clock(x), method="bounded",
                                      bounds=(r,r+t),options={"xatol":1.e-13})
                x = arg.x
                v = -2*beta*x
                proper = t/math.sqrt(1+v*v)
                assert abs(r-x-v*proper)<1.e-6
                assert abs(-arg.fun-beta*x*x-proper)<1.e-6
                if t==1:
                    if r==0:
                        assert abs(arg.fun+1)<1.e-12
                    else:
                        assert -arg.fun>=1+beta*r*r-1.e-11
    print("flat emitter velocity, price and earliest vertical passed")


def optical():
    for L in (.034, 1, 2., 18.):
        for p in (.125, .32, .62, .99, 1.):
            # Positive concave radius (1-s/L)^p. Shear squared 2p(1-p)/(L-s)^2.
            exact = 2*L*(1-p)
            ray = quad(lambda z:2*p*(1-p)*L*z**(p-1),0.,1.)[0]
            assert math.isclose(exact,ray,rel_tol=2.e-11,abs_tol=2.e-11)
            assert 2*p*(1-p)*L<=exact+1.e-12
            for z in np.geomspace(1.e-8,1,60):
                assert z*z<=z**(2*p)*(1+1.e-14)
                assert -2*p/(L*z)>=-2/(L*z)-1.e-8
        r = .01*L
        assert math.isclose(4*math.pi*L*L*(r/L)**2,4*math.pi*r*r)
        assert math.isclose(quad(lambda t:4*math.pi*t*t,-r,0.)[0],4*math.pi*r**3/3)
    print("optical concavity, integrated shear and sharp Minkowski rates passed")


def ruled():
    rho = sp.symbols("rho", positive=True)
    C = sp.Matrix([[1/rho,0],[-1/rho**2,1]])  # d(rho,psi)/d(v,alpha)
    assert sp.simplify(C.T*sp.diag(-1,rho*rho)*C)==sp.Matrix([[0,-1],[-1,rho*rho]])
    for alpha in np.linspace(0,1,25):
        for v in np.geomspace(.1,1.e-18,35):
            r = math.sqrt(2*v)
            psi = alpha-math.log(r)
            best = psi-round(psi)
            lag = 1+r*r-2*r*math.cosh(best)
            assert abs(lag-1)<=2.26*r+r*r
            assert abs(best)<=.5
    print("flat compact null circle and identical terminal separation passed")


if __name__=="__main__":
    flat_clock()
    optical()
    ruled()
