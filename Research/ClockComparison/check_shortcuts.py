"""Algebra and concentration tests for shortcuts.tex."""
from fractions import Fraction as Q
from random import Random
import numpy as np
import scipy.integrate as integrate


rng = Random(813938)


def number():
    return Q(rng.randint(-8,8), rng.randint(1,13))


def vector():
    return np.array([number(),number()],dtype=object)


def matrix():
    a,b,c = number(),number(),number()
    return np.array([[a,b],[b,c]],dtype=object)


def test():
    # The metric is the identity at the evaluation point.
    a = 1+abs(number())
    H = matrix()
    Id = np.eye(2,dtype=object)
    xi,nu,l,P = vector(),vector(),vector(),vector()
    F = -1-abs(number())
    X = xi-H@P
    A = Id-F*H
    T = X-A@l
    # Vary components against a moving frame, and raise indices separately.
    E = np.array([vector(),vector()],dtype=object)
    Eprime = -a*E@H
    dxa = a*(nu+xi)
    assert (E@dxa+Eprime@P-a*E@l-F*Eprime@l == a*E@(nu+T)).all()
    sharp_prime = -2*a*H
    assert (a*(nu-xi)-dxa-sharp_prime@P == -2*a*X).all()
    assert (2*a*A == a*Id+F*sharp_prime+a*Id).all()
    # At the lower end T simplifies and both theta terms drop.
    P = F*l
    S = -F
    theta = np.trace(H)
    assert (xi-H@P-A@l == xi-l).all()
    assert (xi-theta*P-(1+S*theta)*l == xi-l).all()
    # No difference in the norm identity from anisotropic coordinates.
    A1 = np.array([vector(),vector()])
    det = A1[0,0]*A1[1,1]-A1[0,1]*A1[1,0]
    if det:
        inv = np.array([[A1[1,1],-A1[0,1]],[-A1[1,0],A1[0,0]]])/det
        v = A1.T@T
        assert v@inv@inv.T@v == T@T


def run_interval(seed):
    # A smooth noncommuting matrix evolution. No field equations are used
    # for the two transport identities and the comparison of the slopes.
    gen = np.random.default_rng(seed)
    d = 10**gen.uniform(-3,-.3)
    q = gen.normal(size=(8,2))
    def data(t):
        a = 1.3+.25*np.sin(t*9)
        E = np.array([[1+.08*np.cos(4*t), .05*np.sin(6*t)],
                      [.05*np.sin(6*t),1+.14*np.sin(7*t)]])
        dvE = np.array([[-.32*np.sin(4*t),.30*np.cos(6*t)],
                        [.30*np.cos(6*t),.98*np.cos(7*t)]])/d
        inv = np.linalg.inv(E)
        H = dvE@inv/(2*a)
        xi = q[0]+q[1]*t+q[2]*np.sin(5*t)
        nu = q[3]+q[4]*t+q[5]*np.cos(8*t)
        return a,E,inv,H,xi,nu
    def ode(t,p):
        a,E,inv,H,xi,nu = data(t)
        fr = p[3:7].reshape(2,2)
        return d*np.r_[a,a*(nu+xi),(-a*fr@H).ravel(),a*(inv@(nu-xi)),a*fr@nu]
    x0 = np.r_[0.,np.zeros(2),np.eye(2).ravel(),np.zeros(4)]
    sol = integrate.solve_ivp(ode,[1.,0.],x0,dense_output=True,atol=2e-13,rtol=2e-12)
    assert sol.success
    p0 = sol.sol(0.)
    ell = p0[1:3]/p0[0]
    def integrands(t):
        a,E,inv,H,xi,_ = data(t)
        p = sol.sol(t)
        F, P, fr = p[0],p[1:3],p[3:7].reshape(2,2)
        T = xi-H@P-ell+F*(H@ell)
        return d*a*np.r_[fr@T,inv@(ell+2*T)]
    integrated = integrate.quad_vec(integrands,0.,1.,epsabs=1e-11)[0]
    assert np.allclose(integrated,np.r_[p0[-2:],p0[-4:-2]],atol=5e-10,rtol=1e-10)
    return abs(integrated).max()


def run_spikes():
    # Disjoint very narrow peaks in time at different angular labels.
    # Moving the spatial supremum under the integral loses a factor N.
    for n in [2,8,32,128,512,2048]:
        amp = n**.25
        L, inside = amp**2/n,amp**2
        assert L < 1 and inside > 1
        assert np.isclose(inside/L,n)
        # Common-majorant estimate as used with a moving family of tests.
        f = np.exp(np.sin(np.arange(n)))
        diag = (f*amp)**2/n
        assert diag.sum() <= L*(f@f)*(1+1.e-12)
    print('moving spike losses up to',n)


if __name__ == "__main__":
    for _ in range(600):
        test()
    print('600 rational jet tests')
    print('24 noncommuting evolutions, largest integrated component',
          max(run_interval(seed) for seed in range(24)))
    run_spikes()
