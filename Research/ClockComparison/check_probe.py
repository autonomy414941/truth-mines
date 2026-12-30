"""Algebra and scale checks for probe.tex. No PDE solver."""
from fractions import Fraction as F
import numpy as np

rng = np.random.default_rng(230118)
m = np.diag([-1., 1., 1., 1.])


def riem(k, h):
    return (np.einsum("a,c,bd->abcd", k, k, h)+np.einsum("b,d,ac->abcd", k, k, h)
            -np.einsum("a,d,bc->abcd", k, k, h)-np.einsum("b,c,ad->abcd", k, k, h))/2


def polarizations():
    for _ in range(400):
        v, b, d = np.linalg.qr(rng.normal(size=(3, 3)))[0]
        p, q = rng.normal(size=2)
        screen = p*(np.outer(b, b)-np.outer(d, d))+q*(np.outer(b, d)+np.outer(d, b))
        A = np.pad(screen, ((1, 0), (1, 0)))
        freq = np.exp(rng.uniform(-3., 3.))
        kp = freq*np.r_[1., v]
        km = freq*np.r_[-1., v]
        ps = riem(kp, A)
        ms = riem(km, A)
        assert abs((ps*ms).sum()) < 1.e-10*freq**4
        assert abs((ps**2).sum()/freq**4-4*(A*A).sum()) < 1.e-10
        gauge = rng.normal(size=4)
        gauge[0] = v@gauge[1:]
        B = A+(np.outer(gauge, kp)+np.outer(kp, gauge))/freq
        assert abs(np.trace(m@B@m@B)-(A*A).sum()) < 1.e-10
        assert np.max(abs(B@m@kp)) < 1.e-11*freq
        assert np.max(abs(riem(kp, B)-ps)) < 1.e-11*freq**2
        pnorm = kp@kp
        for k in range(6):
            assert np.isclose((ps**2).sum()*pnorm**k, 2**(k+2)*freq**(2*k+4)*(A*A).sum(),
                              rtol=1.e-11, atol=1.e-26)
    print("400 polarizations including gauge terms, two signs and orders zero to five")


def rays():
    # Spatial transfer in the outgoing flat tube for a constant final
    # transverse velocity d, at fixed terminal time.
    # X is the transverse initial label, b the initial value of V.
    # v=b + d.X + |d|^2 u/2 + const, u=sqrt(2)t-v
    for _ in range(200):
        d = rng.normal(size=2)*np.exp(rng.uniform(-2., 3.))
        nu = 1+d@d/2
        # initial labels (z0,x0), db=dz0/sqrt(2), dX=dx0
        du = -np.r_[1/np.sqrt(2), d]/nu
        mat = np.vstack((-np.sqrt(2)*du, np.column_stack((np.zeros(2), np.eye(2)))+np.outer(d, du)))
        assert abs(nu*np.linalg.det(mat)-1) < 1.e-10
        dz = np.r_[1-d@d/2, -np.sqrt(2)*d]
        assert abs(np.linalg.norm(dz)/nu-1) < 1.e-12
        assert np.max(abs(dz@mat-np.array([1., 0., 0.]))) < 1.e-10
        for order in range(5):
            top = np.linalg.det(mat)*nu**(2*order+4)
            assert abs(top/(2*nu**(2*order+3))-.5) < 1.e-10
    print("200 spatial transfer Jacobians, frequency and energy quotients")


def exponents():
    # All expressions are affine in a. Testing both endpoints exactly
    # and excluding simultaneous equality suffices for strict inequalities.
    left, right = F(15, 8), F(2)

    def ledger(a):
        R, T = 2-2*a, 4-3*a
        assert T == 2-a+R
        return (F(3, 2)+T, 1-a+T-R, F(3, 2)+2*T-R, -a-R,
                R-T, T-(1-a), a-2, 1-a, R)

    for l, r in zip(ledger(left), ledger(right)):
        assert max(l, r) <= 0 and min(l, r) < 0
    print("strict exponent margins on (15/8,2) for nine error bounds")


if __name__ == '__main__':
    polarizations()
    rays()
    exponents()
