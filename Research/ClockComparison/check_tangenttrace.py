"""Normalized null directions, spatial currents and depth weights."""
import numpy as np
from scipy.integrate import quad

rng = np.random.default_rng(806041)


def unit():
    v = rng.normal(size=3)
    return v / np.linalg.norm(v)


def local_jet():
    # Independent affine coordinates on Minkowski space.  The level set is
    # t_phys - |z_phys| = v, so div(-grad v) = 2 / |z_phys|.
    M = np.eye(4)+rng.normal(size=(4, 4))*.11
    M[0, 0] += .25
    Mi = np.linalg.inv(M)
    G = M.T@np.diag([-1., 1., 1., 1.])@M
    Gi = np.linalg.inv(G)
    assert G[0, 0] < 0 and Gi[0, 0] < 0
    r = rng.random()+1.
    z, b = unit(), unit()
    dv = np.array([1, *(-z)])@M
    vrot = Mi@np.array([1., *z])
    m = vrot / vrot[0]
    # Normalize the conjugate to enforce g(N,L)=-1 in the source.
    L = (Mi@np.array([1., *b]))/(1.-z@b)
    k, h = L[0], vrot[0]
    n = L/k
    dif = m-n
    np.testing.assert_allclose(dif@G@dif, 2./(k*h), rtol=1e-10)
    df = -dv[1:]/dv[0]
    np.testing.assert_allclose(df, -(m@G)[1:]/(m@G)[0])
    tangents = np.vstack((df, np.eye(3)))
    np.testing.assert_allclose((L@G)@tangents, (L@G)[0]*(df+(n@G)[1:]/(n@G)[0]),
                               rtol=1.e-10, atol=1.e-10)
    # Spatial implicit Hessian at fixed v.
    g = M[1:, :]@tangents
    ddf = g.T@(np.eye(3)-np.outer(z, z))@g/(dv[0]*r)
    W = abs(np.linalg.det(M))
    A, B = W*Gi[1:, 1:], -W*Gi[1:, 0]
    np.testing.assert_allclose(B+A@df, W*vrot[1:]/dv[0], atol=1.e-11)
    np.testing.assert_allclose(np.trace(A@ddf), 2*W/(r*dv[0]), atol=1.e-11)
    assert np.linalg.eigvalsh(A)[0] > 0


def slopes():
    # The full derivative of L/k in the timelike direction is measured
    # by xi - HZ, independent of the incoming derivative of the lapse.
    for _ in range(256):
        a, h, k = 1+rng.random(3)*4
        w = np.sqrt(2*k*h-1)*unit2()
        xi = rng.normal(size=2)
        H = rng.normal(size=(2, 2))
        H += H.T
        # Components in N, L, E. Inner product N.L=-1.
        dNL = np.array([0., -a, *xi])
        dEL = np.column_stack((np.zeros(2), -xi, H))
        pair = np.eye(4)
        pair[:2, :2] = [[0., -1.], [-1., 0.]]
        Ft = np.column_stack((np.zeros(2), -w/k, np.eye(2)))
        val = (k*dNL-w@dEL)@pair@Ft.T/k
        np.testing.assert_allclose(val, xi-H@(w/k), atol=1.e-12)


def unit2():
    u = rng.normal(size=2)
    return u/np.linalg.norm(u)


def depth_checks():
    # Vertical one-dimensional Sobolev tests, including long plateaus
    # in the depth index.  Monotonicity is unnecessary for this bound.
    out = []
    for n in [128, 257, 1024, 4096]:
        j = np.arange(1, n+1)
        ev = rng.random(3*n)
        b = ev.copy()
        for i in reversed(range(len(b)-1)):
            b[i] += b[i+1]/np.sqrt(2.)
        ideal = 3*n-1
        for idx in [np.minimum((j+1)//2, ideal), (j//32+1)*32,
                    rng.integers((j+1)//2, 3*n), j//2+1]:
            weight = (j+1)/(idx+1.)**2
            point = np.bincount(idx, weights=weight)
            assert point.max() <= 4
            val = (weight@(b[idx]**2))/(ev@ev)
            assert val < 4/(1.-1/np.sqrt(2.))**2
            out.append(val)
    # Critical versus faster gaps, integrated in log depth.
    def cost(alpha, upper):
        return quad(lambda j: np.exp((2-alpha)*j)/j, 1., upper)[0]
    assert abs(cost(2, 128)-cost(2, 16)-np.log(8.)) < 1e-10
    assert cost(3, 128)-cost(3, 16) < 1e-8
    return np.max(out)


if __name__ == "__main__":
    for _ in range(480):
        local_jet()
    slopes()
    print("480 transformed light cones and 256 screen jets passed")
    print("Largest depth-weight cost ratio", depth_checks())
