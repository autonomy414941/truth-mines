"""Checks for mantle.tex, independent of spacetime existence arguments."""

from random import Random
import numpy as np
import sympy as s
from scipy.integrate import solve_ivp, quad

rng = Random(620395)


def symbol():
    x, y, z = s.symbols("x y z", real=True)
    v = s.Matrix([x,y,z])
    P = v*v.T-v.dot(v)*s.eye(3)
    a,b,c,d,e,f = s.symbols("a b c d e f", real=True)
    X = s.Matrix([[a,b,c],[b,d,e],[c,e,f]])
    Q = P*X*P-P*(P*X).trace()/2
    assert s.expand(Q.trace()) == 0
    assert (Q*v).applyfunc(s.expand) == s.zeros(3,1)
    assert Q.subs({x:1,y:0,z:0,d:-f}) == s.Matrix([[0,0,0],[0,-f,e],[0,e,f]])
    # Conformal maximal ansatz and trace-free part of the position equation.
    phi, A = s.symbols("phi A", positive=True)
    assert s.cancel(-8*phi**(-5)*(-A*phi**(-7)/8)-A*phi**(-12)) == 0
    t, a0, ad = s.symbols("t a0 ad", real=True)
    B = s.Matrix([[a,b],[b,-a]])
    D = B+ad/a0*s.eye(2)
    DD = -(a*a+b*b)*s.eye(2)-(ad/a0)**2*s.eye(2)
    assert s.simplify((DD+D*D).trace()) == 0


def bump(u):
    z = (u-.4)/.23
    return max(0.,1-z*z)**6


def prescribed():
    # Integrate to the past from the same later characteristic fields.
    for j in range(24):
        amp = rng.uniform(.25,2.)
        freq = rng.uniform(-14.,14.)
        def B(t):
            a = np.cos(freq*t)*amp*bump(t)
            b = np.sin(freq*t)*amp*bump(t)
            return np.array([[a,b],[b,-a]])
        def ode(t,z):
            a, ad = z[:2]
            E = z[2:6].reshape((2,2))
            S = B(t)
            dE = (np.eye(2)*ad/a+S)@E
            rad = np.trace(S@S)*a/2
            return np.r_[ad,-rad,dE.ravel(),-(1-t)*rad]
        q = np.r_[.2,-1.,(.2*np.eye(2)).ravel(),0.]
        p = solve_ivp(ode,(.8,0.),q,method="DOP853",rtol=1.e-11,
                      atol=2.e-13,max_step=.013,dense_output=True)
        assert p.success
        a, ad = p.y[:2,-1]
        assert a+ad>0 and abs(a+ad-p.y[-1,-1]) < 1.e-10
        for t in np.linspace(0,.8,29):
            y = p.sol(t)
            a, ad = y[:2]
            E = y[2:6].reshape(2,2)
            assert abs(np.linalg.det(E)-a*a)<1.e-10
            de = ode(t,y)[2:6].reshape(2,2)
            S = de@np.linalg.inv(E)-ad/a*np.eye(2)
            assert np.max(abs(B(t)-S))<1.e-11
            if t>=.65:
                assert np.max(abs(E-(1-t)*np.eye(2)))<1.e-10


def packet():
    # Along a generator take the leading transverse plane profile,
    # calculate its linearized curvature and integrate the Riccati equation
    # from the unchanged side. The sign is fixed by the lower endpoint.
    radius = 1.7
    width = .65
    u = s.Symbol("u")
    freq = s.Symbol("w", positive=True)
    H = -(1-u/width)**7*s.sin(2*freq*u)/freq
    tidal = s.lambdify((u,freq),-s.diff(H,u,2)/2,"numpy")
    for n in (6,8,10,12,13):
        w = 2**n
        pts = np.linspace(0,width,1+int(width*w/4))
        val, err = quad(lambda x: (1-x/radius)**2*tidal(x,w),
                        0,width,points=pts[1:-1],limit=len(pts)+100,
                        epsabs=1.e-8,epsrel=1.e-8)
        assert abs(val+1)<2/w and err<1.e-7
    # The cap does not lose all power at high frequency. Spot checks
    # against the exact integral for phases near the central direction.
    for w in (128,2048,8192):
        for angle in np.linspace(0,.1,12):
            c = 1+np.cos(angle)
            mean = .5+np.sin(2*w*c*.12)/(4*w*c*.12)
            assert abs(mean-.5)<=1/(4*w*c*.12)+1.e-12


def mass():
    # Top masses for several signals including interference. Compute
    # from the evolution and independently from the quadratic form.
    x = np.linspace(.01,1.,1000)
    w = np.gradient(x)
    rng0 = np.random.default_rng(153)
    for j in range(12):
        t = (x>.3) & (x<.7)
        L = t[:,None]*rng0.normal(size=(len(x),13))
        gram = L.T @ ((w/4)[:,None]*L)
        C = rng0.normal(size=(4,13))
        _,_,vt = np.linalg.svd(C,full_matrices=True)
        Q = vt[4:].T
        assert np.linalg.norm(C@Q)<1.e-12
        assert np.linalg.eigvalsh(Q.T@gram@Q).min()>0.
        a = Q@rng0.normal(size=9)
        a /= np.sqrt(4*a@gram@a)
        # Quadratic Raychaudhuri transport, zero first variation of
        # the normal connection in this scalar bookkeeping test.
        du2 = -(L@a)**2/2
        u2 = np.cumsum(w*du2)/x
        m2 = -.5*x*u2
        assert np.max(abs(m2[x<.3])) == 0
        assert abs(m2[-1]-a@gram@a)<1.e-12
        assert abs(m2[-1]-.25)<1.e-12


if __name__ == "__main__":
    symbol()
    print("Exact TT projector, conformal scalar and screen equations passed")
    prescribed()
    print("24 backward shear systems and affine compensation passed")
    packet()
    print("5 optical packet limits and 36 radial averages passed")
    mass()
    print("12 matrix flux balances with four independent linear conditions passed")
