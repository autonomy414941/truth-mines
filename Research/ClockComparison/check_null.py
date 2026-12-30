"""Checks of null.tex. Numerical tests are separate from the analytic proof."""
from fractions import Fraction as F
import numpy as np

rng = np.random.default_rng(100447)
metric = np.diag([-1., 1., 1., 1.])


def inner(a, b):
    return -a[..., 0]*b[..., 0] + (a[..., 1:]*b[..., 1:]).sum(axis=-1)


def step(x):
    u = np.clip(x, 0., 1.)
    return u**3*(10-15*u+6*u**2), 30*u**2*(1-u)**2, 60*u*(1-u)*(1-2*u)


def sky(t, p):
    c, s = np.cos(t), np.sin(t)
    return np.stack([np.cos(p)*s, np.sin(p)*s, c], axis=-1)


def current(w, e, j, a):
    # C2 cutoffs suffice for the pointwise identities in this test.
    b = (1-w[..., 2])/a
    y, d, d2 = step(b-1)
    psi = step(2*b-1)[0]
    grad = d[..., None]*(w[..., 2, None]*w-np.array([0, 0, 1]))/a
    beta = 1-step(4*e-1)[0]+e*step(.5*e-1)[0]
    m = 4000/a**2
    ang = j*m*psi
    z = ang+m*beta
    X = z[..., None]*np.concatenate([np.ones_like(e)[..., None], w], axis=-1)
    X[..., 0] += j*y
    X[..., 1:] -= j[..., None]*grad
    # Angular matrix eigenvalues in the parallel and meridional directions.
    z1 = z-j*d*w[..., 2]/a
    z2 = z1-j*d2*(1-w[..., 2]**2)/a**2
    return X, (y, grad, z, z1, z2)


def jumps():
    for a in [.32, .035, .0011]:
        n = 120000
        j = rng.random(n)
        w, es, xs, parts = [], [], [], []
        for k in range(2):
            b = rng.choice([0., .7, 1.45, 3.], n)+rng.uniform(0, .95, n)
            w.append(sky(np.arccos(1-a*b), rng.uniform(-np.pi, np.pi, n)))
            es.append(np.exp(rng.uniform(-25, 25, n)))
            X, p = current(w[k], es[k], j, a)
            xs.append(X)
            parts.append(p)
            y, grad, z, z1, z2 = p
            assert min(z1.min(), z2.min()) >= 0
            assert np.min(((j*y+2*z)*(j*y)-j*j*(grad*grad).sum(axis=-1))) >= 0
        # Direct distributional sign and an independent test by the two remainders.
        K = [np.column_stack([e, e[:, None]*q]) for e, q in zip(es, w)]
        lhs = inner(xs[0]-xs[1], K[0]-K[1])
        rhs = np.zeros(n)
        chord = .5*((w[0]-w[1])**2).sum(axis=-1)
        for i, k in [(0, 1), (1, 0)]:
            y, grad, z = parts[k][:3]
            rhs += es[i]*(j*(y-parts[i][0]+(grad*w[i]).sum(axis=-1))+z*chord)
        # Resolve cancellation in the two differences against the magnitude
        # of the original products, including coincident large null vectors.
        den = 1+((np.abs(xs[0])+np.abs(xs[1]))*
                 (np.abs(K[0])+np.abs(K[1]))).sum(axis=-1)
        assert np.min(rhs) >= 0
        assert np.max(np.abs(lhs-rhs)/den) < 2.e-13
        print("angular threshold", a, "jump inequalities", n)

    # At the reference direction the angular current vanishes. Without either
    # energy correction a competing branch violates the required jump sign.
    for e1, e2 in [(1., 1.e12), (1.e-12, 1.)]:
        a = .08
        w1, w2 = np.array([0., 0., 1.]), np.array([1., 0., 0.])
        L1, L2 = np.r_[1., w1], np.r_[1., w2]
        e1, e2, j = map(np.array, (e1, e2, 1.))
        A = current(w1, e1, j, a)[0]-current(w2, e2, j, a)[0]
        plain = current(w1, j, j, a)[0]-current(w2, j, j, a)[0]
        assert inner(A, e1*L1-e2*L2) > 0
        assert inner(plain, e1*L1-e2*L2) < 0
    print("detected both errors when omitting the energy corrections")


def jacobian():
    # Hessian with arbitrary mixed terms annihilating the generating ray.
    for _ in range(200):
        a, j = .25, np.array(rng.uniform(.1, 1.))
        t, p = np.arccos(1-a*rng.uniform(1.12, 1.88)), rng.uniform(-3., 3.)
        w, e = sky(t, p), np.array(rng.uniform(.3, 9.))
        X, (_, _, z, z1, z2) = current(w, e, j, a)
        L = np.r_[1., w]
        polar = np.r_[0., sky(t+np.pi/2., p)]
        azimuth = np.r_[0., -np.sin(p), np.cos(p), 0.]
        frame = np.array([L, polar, azimuth])
        M = rng.normal(size=(3, 3))
        M += M.T
        dK = frame.T@M@frame@metric
        h = 2.e-6*e
        def ext(K):
            return current(K[1:]/np.linalg.norm(K[1:]), K[0], j, a)[0]
        dX = np.array([(ext(e*L+h*col)-ext(e*L-h*col))/(2*h)
                       for col in dK.T])
        theory = (z2*M[1, 1]+z1*M[2, 2])/e
        assert abs(np.trace(dX)-theory)/(1+z/e) < 1.e-7
    print("200 angular current divergences including arbitrary mixed Hessians")


def projection():
    for _ in range(200):
        t, p = rng.uniform(.2, 2.9), rng.uniform(-2., 2.)
        w = sky(t, p)
        T = sky(t+np.pi/2, p)
        P = np.r_[-np.sin(p), np.cos(p), 0.]
        s, N = rng.uniform(.3, 7.), rng.uniform(.6, 3.)
        R = rng.normal(size=(3, 3))
        a = R.T@R+np.eye(3)
        Fm = np.linalg.inv(np.linalg.cholesky(a)).T
        B = .25*N*Fm@sky(t+.2, p-1.)
        actual = abs(np.linalg.det(np.array([N*Fm@w-B, s*N*Fm@T, s*N*Fm@P])))
        theory = (s*N)**2*(N-B@a@Fm@w)/np.sqrt(np.linalg.det(a))
        assert abs(actual/theory-1) < 1.e-12
    print("200 frozen cone projections with shift")


def scales():
    a, b = F(3, 4), F(1, 4)
    bad = a*(2-b)
    loss = (F(2, 3)+bad/3-1)/2
    assert bad == F(21, 16) and loss == F(5, 96)
    for n in range(10, 250):
        H = 2.**(-n)
        assert H*(H**float(-a)+H**float(b/2-1)) < 2.1*H**.125
        assert ((H**2 + H**(2/3)*H**float(bad/3))/H)**.5 < 2.*H**float(loss)
    print("dyadic costs, good exponent 1/8 and bad exponent", loss)


if __name__ == "__main__":
    jumps()
    jacobian()
    projection()
    scales()
