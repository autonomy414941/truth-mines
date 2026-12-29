"""A numerical deformation on anisotropic vacuum characteristic data.

Tests tilted.tex. This is a computation on one null sheet, not a claim
that these data extend to a complete spacelike initial surface. The
graph uses the moving metric and the adjoint density evaluated on that
graph. Its expansion uses a direct derivative of the nonlinear flux,
not the integrated Picard equation. Python 3, NumPy and SciPy.
"""
import numpy as np
from scipy.integrate import cumulative_trapezoid, trapezoid
from numpy.polynomial.legendre import leggauss

frequency = 1.7


def fields(z, t, amp):
    w = frequency
    d = 1-z*z
    k = (amp*w/2)*d
    kp = -amp*w*z
    a = d*np.exp(amp*d*np.sin(w*t))
    # S=diag(-k cos(wt), k cos(wt)), b=k^2 cos^2(wt).
    # The rhs of (d_t+2)zeta is d_z b + p_z + p a_z/a
    # where p=k cos(wt). Use the unique bounded solution.
    def c(n):
        return (2*np.cos(n*w*t)+n*w*np.sin(n*w*t))/(4+(n*w)**2)

    def s(n):
        return (2*np.sin(n*w*t)-n*w*np.cos(n*w*t))/(4+(n*w)**2)
    torque = k*kp*(0.5+c(2))+2*kp*c(1)-amp*z*k*s(2)
    return a, torque, (k*np.cos(w*t))**2


def forcing(z, t, amp):
    # Angular derivatives at constant t by centered differences.
    h = 1.e-4
    a, zeta, _ = fields(z, t, amp)
    am, zm, _ = fields(z-h, t, amp)
    ap, zp, _ = fields(z+h, t, amp)
    return -(ap-2*a+am)/(2*h*h)-(ap*zp-am*zm)/(2*h)-a*zeta*zeta


def bint(z, t, amp):
    w = frequency
    return (amp*w*(1-z*z)/2)**2*(t/2+np.sin(2*w*t)/(4*w))


def outgoing(z, t, amp, mass):
    # Integrate the bounded particular solution from the past using
    # fixed-order Gauss quadrature. Then add the exact homogeneous mode.
    p, w = leggauss(104)
    b0 = bint(z, t, amp)
    u = np.zeros_like(t)
    for delta, wt in zip(14*(1+p), 14*w):
        u += wt*np.exp(-delta+bint(z, t-delta, amp)-b0)*forcing(z, t-delta, amp)
    assert np.max(u) < 2 and np.min(u) > 0
    return u-mass*np.exp(-t-b0)


def solve(amp, n=4000):
    z = np.linspace(-1., 1., n+1)
    cut = 0.28
    y = np.maximum(0, (z-cut)/(1-cut))
    bump = np.exp(1-1/np.maximum(y, 1.e-5))
    mass = 32*bump
    H = 2-mass
    f = np.zeros_like(z)

    def primitive(v):
        return cumulative_trapezoid(v, z, initial=0.)

    for step in range(150):
        a, torsion, b = fields(z, f, amp)
        psi = np.exp(2*primitive(torsion))
        c = trapezoid(psi*H, z)/trapezoid(psi, z)
        flux = primitive(psi*(H-c))
        deriv = np.empty_like(z)
        deriv[1:-1] = flux[1:-1]/(a[1:-1]*psi[1:-1])
        deriv[0], deriv[-1] = (H[0]-c)/2, -(H[-1]-c)/2
        out = primitive(deriv)
        out -= out.max()+0.2
        if np.max(abs(out-f)) < 1.e-12:
            break
        f = 0.3*f+0.7*out
    else:
        raise RuntimeError("fixed point iteration did not converge")
    assert c < -1 and max(f) < 0
    a, torsion, b = fields(z, f, amp)
    u = outgoing(z, f, amp, mass)
    assert min(u) < 0 < max(u)
    d = np.gradient(f, z, edge_order=2)
    L = np.gradient(a*d, z, edge_order=2)+2*a*torsion*d
    error = np.max(abs(L-H+c))
    theta = u-L-b*a*d*d
    print("amplitude %+.3f n %5d c %+.5f max outgoing %+.5f residual %.3g"
          % (amp, n, c, max(theta), error))
    assert max(theta) < -1 and error < 0.002
    return error


if __name__ == "__main__":
    for alpha in (0., 0.02, -0.04, 0.06):
        coarse = solve(alpha, 2000)
        fine = solve(alpha, 4000)
        assert fine < 0.6*coarse
