"""Numerical checks of polar comparison, signed area and the sharp pulse."""
import numpy as np
from numpy.linalg import norm
from scipy.integrate import solve_ivp, quad


def pulse():
    def f(x):
        return np.exp(-1/(1-x*x)) if abs(x)<1. else 0.
    def fp(x):
        return -2*x*f(x)/(1-x*x)**2 if abs(x)<1. else 0.
    Q = quad(lambda x:fp(x)**2,-1.,1.,epsabs=1.e-13)[0]
    shear_limit = 2*f(0.)*np.sqrt(2)
    U0,U1,center = .07,-1.23,-.5
    d = U0-U1
    lead = 2*Q*(center-U1)*(U0-center)/d
    for a in [.02,.005,.001,.00025]:
        # x=(center-U)/a, increasing to the past.
        def step(x,u):
            y,yp,p,q,_,_=u
            w = np.exp(2*a*f(-x))
            dp,dq=a/(w*y*y),a*w/(y*y)
            gamma = -2*fp(-x) + (dp/p-dq/q)/a
            return [yp,-a*a*fp(-x)**2*y,dp,dq,
                    a*abs(gamma)/np.sqrt(2),-yp/(a*y)]
        init = [1.,0.,U0-center-a,U0-center-a,0.,0.]
        sol = solve_ivp(step,[-1.,1.],init,method="DOP853",
                        rtol=1.e-12,atol=1.e-14,max_step=.004)
        assert sol.success
        y,b,p,q,magn,_=sol.y[:,-1]
        final = y+b*(center-a-U1)/a
        # Exact integral over the linear tail of Y.
        idx = (center-a-U1)/(y*final)
        loss=1-(p+idx)*(q+idx)*final**2/d**2
        print("width",a,"area loss / a",loss/a,"shear / a",magn/a)
        assert abs(loss/a-lead)<3*a
        assert abs(magn/a-shear_limit)<12*a
        assert abs(b/a**2+Q)<4*a*a
    print("limiting coefficients",lead,shear_limit)


def phase(rng):
    # c is allowed to be very large during a short part of a ray.
    for _ in range(2500):
        c = rng.lognormal(0.,rng.uniform(0.,2.),50)
        c[rng.integers(50)] *= np.exp(rng.uniform(-15,13))
        p = rng.random(50)
        p0 = rng.random()
        j = c.mean()**2*rng.random()
        f = (2*c+1)*(c-1)**2/3
        z = f.mean()+np.var(c)+c.mean()**2-j
        assert abs(j-1) < 6*(z**.5+z**(2/3))
        assert 1-j/c.mean()**2 <= 5*z
        lhs = p0/3+2*np.mean(p*c**3)/3-p0*j
        rhs = np.mean(p*f)+p0*(np.mean(c*c)-j)+np.mean((p-p0)*(c*c-1/3))
        assert abs(lhs-rhs) < 1.e-13*(1+np.mean(c**3))
    for _ in range(430):
        b = rng.lognormal(size=(3,16))
        jac = b**3
        diff = np.sqrt(jac)-1
        a = norm(np.sqrt(jac.prod(axis=0))-1)
        upper = norm(diff[0])+norm(np.sqrt(jac[0])*diff[1])+norm(np.sqrt(jac[0]*jac[1])*diff[2])
        assert a<=upper+1.e-10
    print("2500 spiky convexity tests and 430 Jacobian compositions")


def signed():
    # Surface of revolution r=1+a f(mu). For w=e_z the tangential flux is
    # -int r (1-mu^2) r' dmu. The divergence is -2 mu/r.
    x,w=np.polynomial.legendre.leggauss(512)
    for k in [2,8,19,37,90,120]:
        a = .002
        r = 1+a*(np.sin(k*x)+x)
        dr=a*(k*np.cos(k*x)+1)
        s = -np.sum(w*r*dr*(1-x*x))
        v = -np.sum(w*x*(r*r-1))
        assert abs(s-v)<1.e-12 and abs(s)<6*a
    print("signed normal flux on six corrugated spatial cuts")


if __name__=="__main__":
    pulse()
    phase(np.random.default_rng(992148))
    signed()
