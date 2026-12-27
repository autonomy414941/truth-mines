"""Independent small-positive-frequency check of the horizon coefficient.

For (B0,B1)=(r*f,g) chi(r) r^(i nu) {}_2Y_{2m}, chi=(1-r0/r)^6 above r0
and zero below, solve the radial Laplace problem by a decaying adjoint
and a regular Frobenius series. The cutoff has five continuous derivatives,
sufficient here since this is only a numerical test. Project with the left
spheroidal eigenvector normalized by its degree-two coefficient.

We vary the spin, m, nu, radial cutoff, angular truncation and the
scaled outer radius. The predictions come from the time-domain result,
not from the integration. Run with python3 frequency.py (NumPy, SciPy).
"""
import math
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.linalg import eig


def harmonics(a, m, s, n):
    """Galerkin angular operator in spin-weighted spherical harmonics."""
    l = np.arange(2, n+2, dtype=float)
    j = l[1:]
    off = np.sqrt((j*j-m*m)*(j*j-4)/(4*j*j-1))/j
    X = np.diag(-2*m/(l*(l+1)))+np.diag(off,1)+np.diag(off,-1)
    S2 = np.eye(n)-X@X
    S2[-1,-1] -= ((n+2)**2-m*m)*((n+2)**2-4)/((n+2)**2*(4*(n+2)**2-1))
    O = np.diag(6-l*(l+1)+2j*m*a*s)-4j*a*s*X+(a*s)**2*S2
    eigs, left = eig(O, left=True, right=False)
    k = np.argmin(np.abs(eigs))
    u = left[:,k].conj()/np.conj(left[0,k])
    assert np.linalg.norm(u@O-eigs[k]*u) < 5.e-12
    return eigs[k], u@S2[:,0], u@X[:,0]


def radial(a, m, nu, s, r0=4., n=8, outer=52., tol=7.e-13, f=0., g=1.):
    M = 1.
    d = 2*math.sqrt(M*M-a*a)
    R, Rm = M+d/2, M-d/2
    lam, S2, cos = harmonics(a, m, s, n)
    c = -1+2*((R*R+a*a)*s+1j*a*m)/d
    # Evaluate Q, dQ/dr of the regular H+ solution at R+d/4.
    h = d/4
    last, value = 0., 1.
    Q, dQ = 1., 0.
    for k in range(48):
        new = -h*((k*(k-3)+4*R*s*k+lam-4-6*R*s)*value
                  + 2*s*(k-4)*h*last)/(d*(k+1)*(k+c))
        Q += new
        dQ += (k+1)*new/h
        last, value = value, new
    assert abs(value) < 1.e-22
    rc = R+h
    assert outer/s > r0 > rc
    # In log radius, Y=r^5 w and Z=dY/d(log r).
    def rhs(t, state):
        Y, Z, acc = state
        r = math.exp(t)
        A = r*r+a*a
        delta = (r-R)*(r-Rm)
        b0 = delta/r**2
        b1 = (6*(r-M)-2*(A*s+1j*a*m))/r
        b2 = 30*b0-30*(1-M/r)+10*(a*a*s+1j*a*m)/r+lam
        dZ = -((b1-11*b0)*Z+b2*Y)/b0
        source = 0j
        if r > r0:
            p = (a/d)*math.log((r-R)/(r-Rm))
            x = r+(2*M/d)*(R*math.log(r-R)-Rm*math.log(r-Rm))
            # Transform of the t=0 terms of the BL equation for B.
            time2 = A*A/delta-a*a*S2
            time1 = -4j*m*M*a*r/delta+4*(M*(r*r-a*a)/delta-r-1j*a*cos)
            initial = time2*(g+s*r*f)-time1*r*f
            source = -np.exp(-s*x-1j*m*p+1j*nu*t)*initial*(1-r0/r)**6
        return Z, dZ, source*Y/r**4
    state = (1.+0j,0j,0j)
    for lo,hi in [(outer/s,r0),(r0,rc)]:
        out = solve_ivp(rhs, [math.log(lo),math.log(hi)], state, method="DOP853",
                        rtol=tol, atol=np.array([tol*.1,tol*.1,tol*1.e-6]))
        assert out.success
        state = out.y[:,-1]
    Y,Z,acc = state
    w = Y/rc**5
    dw = (Z-5*Y)/rc**6
    delta = (rc-R)*(rc-Rm)
    k = (rc*rc+a*a)*s+1j*a*m
    J = delta*w*dQ+((2*k-4*(rc-M))*w-delta*dw)*Q
    return acc/J


def expected(a, m, nu):
    d = 2*math.sqrt(1-a*a)
    c = -1+2j*a*m/d
    P = d**4*c*(c+1)*(c+2)*(c+3)/24
    def integrand(z):
        return np.exp(-z+1j*nu*math.log(z))*(-math.expm1(-z)/z)**3
    integral,err = quad(integrand, 0., 65., epsabs=1.e-12, epsrel=1.e-12,
                        complex_func=True, limit=300)
    assert abs(err) < 5.e-11
    return P*integral/5


def quotient(a, m, nu, k, **kwargs):
    s = 2.**(-k)
    base = np.array([radial(a,m,nu,j*s,**kwargs) for j in (1,2,3,4)])
    return np.dot([1,-3,3,-1],base)*s**(-2+1j*nu)/expected(a,m,nu)


if __name__ == "__main__":
    for a, m, nu in [(.6,2,0.),(-.6,-1,0.6),(.92,-2,-.9),(-.3,1,1.2)]:
        print("a, m, nu =",a,m,nu, "prediction",expected(a,m,nu))
        for k in [8,10,12,14,16]:
            z = quotient(a, m, nu, k)
            print(f"  k={k:2d}  ratio={z:.8f}  error={abs(z-1):.5g}")
        z1 = quotient(a, m, nu, 16, n=14, outer=69., tol=2.5e-13)
        z2 = quotient(a, m, nu, 16, n=12, outer=58., r0=7.5)
        print(f"  refined={z1:.8f}  shifted cutoff={z2:.8f}")
        assert abs(z-z1) < 4.e-4 and max(abs(z-1),abs(z2-1)) < .05
    # Check the position datum and a choice cancelling both time levels.
    for nu in [0., 0.65, -0.5]:
        A = 2+1j*nu
        args = (.64, -2, nu, 16)
        f_only = quotient(*args, f=1.,g=0.)/A
        zero = quotient(*args, f=1.,g=-A)/A
        print(f"nu={nu}: normalized position {f_only:.7f}, cancellation {zero:.7f}")
        assert abs(f_only-1)<.055 and abs(zero)<.055
