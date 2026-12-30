"""Algebra, concentration and normalization checks for shells.tex."""
from fractions import Fraction
import numpy as np

m = np.diag([-1., 1., 1., 1.])
rng = np.random.default_rng(1381720)


def symbols(k, h):
    c0 = (np.einsum("c,ab->abc", k, h)
          + np.einsum("b,ac->abc", k, h) - np.einsum("a,bc->abc", k, h))/2
    c = np.einsum("ae,ebc->abc", m, c0)
    r0 = np.einsum("c,adb->abcd", k, c0)
    r = r0-r0.swapaxes(2, 3)
    ric = np.einsum("ac,abcd->bd", m, r)
    b = (np.einsum("aae,edb->bd", c, c)
         - np.einsum("ade,eab->bd", c, c))
    return r, ric, b-m*np.sum(m*b)/2


def gauge(k, v):
    return np.outer(k, v)+np.outer(v, k)


def stress():
    hats = []
    for _ in range(200):
        k = rng.normal(size=4)
        k /= np.linalg.norm(k)
        v = rng.normal(size=4)
        for a in symbols(k, gauge(k, v)):
            assert np.max(abs(a)) < 2.e-14
        h = rng.normal(size=(4, 4))
        h = (h+h.T)/2
        _, ric, _ = symbols(k, h)
        d = h@m@k - k*np.sum(m*h)/2
        pol = (gauge(k, d) - (k@m@k)*h)/2
        assert np.max(abs(pol-ric)) < 1.e-13
        u, _ = np.linalg.qr(rng.normal(size=(3, 3)))
        k = np.r_[rng.choice([1., -1.]), u[:, 0]]/np.sqrt(2)
        p, q = rng.normal(size=2)
        H = np.zeros((4, 4))
        H[1:, 1:] = u[:, 1:]@np.array([[p, q], [q, -p]])@u[:, 1:].T
        for h in [H, H+gauge(k, v), H+gauge(k, 10*v)]:
            r, ric, Q = symbols(k, h)
            assert np.linalg.norm(ric) < 4.e-14
            assert np.linalg.norm(-Q-.25*np.sum(H**2)*np.outer(k, k)) < 1.e-11
            assert np.linalg.norm(r[0, :, 0, :]+H/4) < 1.e-13
            assert abs(np.sum(r*r)-np.sum(H*H)) < 2.e-11
            hats.append(abs(np.sum(r*r)+8*Q[0, 0]))
    print("200 gauge tests and 600 on-shell polarizations. Max error", max(hats))


def curvature_identity():
    # Direct coordinate curvature on a spatially homogeneous diagonal shear.
    # Integrating a pure Rosen packet gives the quadratic memory sign.
    u = np.linspace(-4., 4., 16001)
    r = np.exp(-u**2)
    rp = -2*u*r
    rpp = (4*u*u-2)*r
    trap = np.trapezoid if hasattr(np, 'trapezoid') else np.trapz
    for a in [.03, .01, .003, .001]:
        # For -2 du dv + (1+ar) dx^2 + (1-ar) dy^2
        # integrate R_uu. The derivative part is a boundary term.
        ric = np.zeros_like(u)
        for sign in [1, -1]:
            ric += (-.5*sign*a*rpp/(1+sign*a*r)
                    + .25*a*a*rp**2/(1+sign*a*r)**2)
        actual = trap(ric, u)/a**2
        leading = -.5*trap(rp**2, u)
        print("Rosen integral checked at amplitude", a, "relative", actual/leading)
        assert abs(actual/leading-1) < 2*a**2


def scale_checks():
    f = Fraction
    for g in [f(1, 5), f(1, 2), f(1), f(9, 4)]:
        for q in [1+g, 1+2*g, 2+g, 3+2*g-f(1, 101), 6+2*g]:
            h = q-1
            beta = g-h/2
            assert 2*beta == 2*g-h
            # r exponents in (F)
            k = -h+min(g/2, h/2)
            assert k < 0 and k+h > 0
            assert 2*(g-h)+h/2 > k+beta
            if beta > 0:
                assert 2+2*beta > 1
            # exponent of the resolved curvature norm in a shell
            assert (g-2*h)+h/2 == beta-h
            assert 2*g-2*h+h/2 > beta-h
    print("20 exponents including both sides of beta=0")


def frequency_tests():
    # Thickness h and a pure unresolved mode. Curvature can be large
    # despite the failure of every fixed-width spectral test.
    scales = (32, 64, 128, 256)
    for j in scales:
        n = 1 << 18
        k = np.fft.fftfreq(n, d=1/n)
        t = np.arange(n)/n-.5
        h = 1./j
        a = j**(-.7)
        K = (np.sqrt(h)+np.sqrt(a))/h
        grad = np.exp(-(t/h)**2)
        F = abs(np.fft.fft(grad))**2
        low = F[abs(k)*2*np.pi <= K].sum()/F.sum()
        assert low <= 4*K*h
        resolved = grad*np.cos(2*np.pi*2*j*t)
        hidden = grad*np.cos(2*np.pi*2*j*j*t)
        out = []
        for Z in (resolved, hidden):
            spec = abs(np.fft.fft(Z))**2
            out.append(spec[abs(k) <= 5*j].sum()/spec.sum())
        assert out[0] > .999 and out[1] < 1.e-20
        print("h", h, "low gradient fraction", round(low, 4),
              "resolved/hidden fractions", *out)


if __name__ == "__main__":
    stress()
    scale_checks()
    curvature_identity()
    frequency_tests()
