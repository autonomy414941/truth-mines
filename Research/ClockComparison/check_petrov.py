"""Checks for petrov.tex. NumPy, SciPy and SymPy, run with -W error."""
from fractions import Fraction as Fr
import itertools
import math

import numpy as np
import sympy as sp
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad
from scipy.special import eval_legendre


def directions(nz, na):
    zs, ws = leggauss(nz)
    for z, w in zip(zs, ws):
        a = np.sqrt(1-z*z)
        for phi in np.arange(na)*(2*np.pi/na):
            c, s = np.cos(phi), np.sin(phi)
            n = np.array([a*c, a*s, z])
            frame = np.array([[z*c, z*s, -a], [-s, c, 0]])
            yield n, frame, w/(2*na)


def punctures():
    a, eps = 0.013, 0.00031
    positions, masses = [], []
    for n, _, w in directions(4, 8):
        positions.append(n)
        masses.append(w*(1+10*eps*eval_legendre(2, n[2])+14*a*eval_legendre(3, n[0])))
    pos, mass = np.array(positions), np.array(masses)
    assert np.min(mass)>0
    err = 0.
    for n, _, _ in directions(11, 19):
        coeff = np.array([np.dot(eval_legendre(j, pos@n), mass) for j in range(5)])
        desired = np.array([1, 0, eps*(3*n[2]**2-1), a*(5*n[0]**3-3*n[0]), 0])
        err = max(err, np.max(np.abs(coeff-desired)))
    assert err < 3e-14
    print("32 positive puncture weights, moments through degree four, max error %.3g" % err)


def cubic():
    x, y, z, u, v = sp.symbols("x y z u v")
    coords = [x, y, z]
    cubic = 5*x**3-3*x*(x*x+y*y+z*z)
    h = sp.hessian(cubic, coords)
    assert h.trace()==0
    # Basis and unit direction to first order.
    E = h.subs({x:u,y:v,z:1})
    e = sp.Matrix([[1,0,-u], [0,1,-v]])
    A = e*E*e.T
    P = A-sp.eye(2)*A.trace()/2
    t = sp.Symbol("t")
    jet = P.subs({u:t*u,v:t*v}).applyfunc(lambda p: p.series(t,0,2).removeO().subs(t,1))
    assert jet == 15*u*sp.diag(1,-1)
    print("harmonic cubic screen jet", jet)


def stf(A):
    return A-np.trace(A)*np.eye(2)/2


def test_weyl():
    rng = np.random.default_rng(2119)
    def mat():
        A = rng.normal(size=(3,3))
        return A+A.T-2*np.eye(3)*np.trace(A)/3
    E, G = mat(), mat()
    J = np.array([[0, -1], [1, 0]])
    def P(e):
        return stf(e@E@e.T) + J@stf(e@G@e.T)
    def D(n, e):
        return -2*e@E@n-2*J@e@G@n
    # Compare derivatives in exactly parallel frames on great circles.
    h = 0.00022
    worst = np.zeros(5)
    fixed = np.zeros(2)
    for n, e, wt in directions(23, 48):
        S, d = P(e), D(n,e)
        B = np.trace(S@S)/2
        assert B>0
        def moved(k, angle):
            f = e.copy()
            c,s = np.cos(angle), np.sin(angle)
            f[k] = c*e[k]-s*n
            m = c*n+s*e[k]
            W = P(f)
            return W, D(m,f), np.trace(W@W)/2
        lap, lapb = np.zeros((2,2)), 0.
        der, dd, db = [], [], []
        for k in range(2):
            A, U, b = moved(k,h)
            C, V, c = moved(k,-h)
            lap += (A+C-2*S)/h**2
            lapb += (b+c-2*B)/h**2
            der.append((A-C)/(2*h))
            dd.append((U-V)/(2*h))
            db.append((b-c)/(2*h))
        der, dd = np.array(der), np.array(dd)
        res = 0.
        for i,j,k in itertools.product(range(2), repeat=3):
            res = max(res,abs(der[i,j,k]-((i==j)*d[k]+(i==k)*d[j]-(j==k)*d[i])/2))
        worst = np.maximum(worst,[res,np.linalg.norm(lap+2*S),
                     np.linalg.norm(stf((dd+dd.T)/2)+2*S),
                     np.linalg.norm(S@d-db), abs(lapb-d@d+4*B)])
        # Independently integrate the leading affine identity and the final square.
        q = np.array([.211, -.08, .434])
        f = q@n + .17*n[0]*n[1]
        p = e@(q+.17*np.array([n[1],n[0],0]))
        lap_f = -2*q@n-6*.17*n[0]*n[1]
        torsion = np.linalg.norm(S@p+d/4)**2
        gradient = np.linalg.norm(2*np.sqrt(B)*p+(S@d)/(2*np.sqrt(B)))**2
        fixed += wt*np.exp(4*f)*np.array([(torsion+B*(1-lap_f))/5,gradient/4])
    assert max(worst) < 4e-5, worst
    assert abs(fixed[0]-fixed[1]) < 2e-11 and fixed[0]>0
    print("mixed electric/magnetic tests, derivative errors", worst)
    print("fixed non-axisymmetric profile, affine and Hardy coefficients", fixed)


def coefficients():
    B, DD = sp.symbols("B DD")
    V4 = (B+DD/16-(DD-4*B)/4-(DD-4*B)/8)/5
    assert sp.expand(V4-B/2+DD/16)==0
    assert sp.expand(V4-DD/16+(DD-4*B)/8)==0
    assert sp.expand(DD/4-2*(DD-4*B)/9-DD/36-8*B/9)==0
    # Scaled potential obtained directly by the linear transport integrals.
    x, l = sp.symbols("x l", positive=True)
    def solve(F, decay):
        return sp.simplify(sp.integrate(l**(decay-1)*F,(l,0,l))/l**decay)
    S = l**3*x
    Z = solve(-S.diff(x),2)
    W = solve(Z**2-solve((S**2).diff(x,2)-2*(S*Z).diff(x),0),1)
    assert Z==-l**3/5 and W==-9*l**6/175
    assert Fr(7,9)*Fr(3,8)-Fr(9,25)==Fr(-41,600)
    print("transport, cancellation, test coefficients and scaled potential", W)


def negative():
    # A C^3 cutoff for quadrature only. Check (a) the direct potential
    # and (b) the affine square plus the terminal signed expansion.
    def line(L, g):
        def sample(t):
            d = 1-(t/L)**2
            a = d**4
            p = -8*t/(L**2-t*t)
            p2 = -8*(L**2+t*t)/(L**2-t*t)**2
            if g:
                a /= (1+t*t)**(1/6)
                p -= t/(3*(1+t*t))
                p2 -= (1-t*t)/(3*(1+t*t)**2)
            return a**6*np.array([1,t*t,t*p,p*p,t*t*p*p,p2,t*t*p2])
        return np.array([2*quad(lambda t:sample(t)[i],0,L,epsabs=1e-11,
                             epsrel=1e-11,limit=240)[0] for i in range(7)])
    X, Y = line(160, True), line(1800, False)
    X, Y = X/X[0], Y/Y[0]
    direct = X[4]+X[1]*Y[3]-9/175
    affine = (1/25+2*X[2]/5+X[4]+X[1]*Y[3]-X[6]-X[1]*Y[5])/7
    assert abs(affine-direct)<1e-10 and direct<-0.004
    print("concentrating profile, potential and affine coefficients", direct, affine)
    assert abs(math.pi-quad(lambda t:1/(1+t*t),-np.inf,np.inf)[0])<1.e-10


if __name__=="__main__":
    punctures()
    cubic()
    test_weyl()
    coefficients()
    negative()
