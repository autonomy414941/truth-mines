"""Independent symbol and transport checks for intermittent.tex."""
from itertools import permutations
import numpy as np
from scipy.integrate import solve_ivp
from numpy.linalg import norm

rng = np.random.default_rng(239500)
g = np.diag([-1,1,1,1])
signs = np.diag(g)
tensor = np.zeros((4,4,4,4))
for p in permutations(range(4)):
    tensor[p] = round(np.linalg.det(np.eye(4)[list(p)]))
vol = tensor[0,1:,1:,1:]
star = np.einsum("abuv,ui,vj->abij",tensor,g,g)/2


def weyl():
    def stf():
        A = rng.normal(size=(3,3))
        return A+A.T-2*np.trace(A)*np.eye(3)/3
    E, B = stf(), stf()
    C = np.zeros_like(tensor)
    C[0,1:,0,1:] = E
    C[1:,0,1:,0] = E
    C[1:,0,0,1:] = -E
    C[0,1:,1:,0] = -E
    D = np.einsum("jkl,il->ijk",vol,B)
    C[0,1:,1:,1:] = D
    C[1:,0,1:,1:] = -D
    C[1:,1:,0,1:] = D.transpose(1,2,0)
    C[1:,1:,1:,0] = -D.transpose(1,2,0)
    C[1:,1:,1:,1:] = -np.einsum("ijm,kln,mn->ijkl",vol,vol,E)
    return C


def bel(C):
    dual = np.einsum("abij,ijcd->abcd",star,C)
    Q = np.zeros_like(C)
    for D in (C,dual):
        Q += np.einsum("aics,bids,i,s->abcd",D,D,signs,signs)
    return Q


def flux():
    for _ in range(110):
        E, _ = np.linalg.qr(rng.normal(size=(3, 3)))
        k = np.r_[1., E[:, 0]]
        f = np.outer(g@k, np.r_[0., E[:, 1]])
        f -= f.T.copy()
        w = np.einsum("abij,ij->ab",star,f)
        N = np.einsum("ab,cd->abcd", f, f)-np.einsum("ab,cd->abcd", w, w)
        base = weyl()
        for a in (1., .2, .001, .00002, 0.):
            C = N+a*base
            Q = bel(C)
            incidence = k@Q[:, 0, 0, 0]
            longitudinal = k@C[:, 0, :, 0]@k
            assert incidence >= longitudinal**2-1.e-10
            if a == 0.:
                assert abs(incidence) < 1.e-10
                w4 = np.einsum("i,j,k,l->ijkl", *([g@k]*4))
                assert norm(Q-Q[0,0,0,0]*w4) < 1.e-10
    print("null tangency, rank one and tidal contraction, 550 polarizations")


def ellipticity():
    fields = []
    for i in range(4):
        for j in range(i+1,4):
            F = np.zeros((4,4))
            F[i,j] = 1.
            fields.append(F-F.T)
    def constraints(z,F):
        d = np.einsum("a,bc->abc",z,F)
        c = d+d.transpose(1,2,0)+d.transpose(2,0,1)
        return np.r_[c.ravel(), z@g@F]
    for _ in range(200):
        z = rng.normal(size=4)
        z /= norm(z)
        op = np.stack([constraints(z,F) for F in fields], axis=1)
        assert np.linalg.eigvalsh(op.T@op+z[0]**2*np.eye(6))[0] > .07
    z = np.array([1, 1, 0, 0])
    assert np.linalg.matrix_rank(np.stack([constraints(z,F)
                                           for F in fields], axis=1)) == 4
    print("time-averaged Maxwell symbol including a null degeneracy")


def mean_transport():
    # A nonvacuum two-dimensional example tests the kinematic identity.
    # g = -dt^2 + b(t)^2 dx^2 with b(t) = 1+h sin(t/h).
    # T is parallel on every vertical, so pi(V)_xx = 2 b b'.
    # R_x0x0 = -b b'' determines the sign of the correction.
    for D in (1., 3., 6.):
        for h in (.1, .03, .001, .0001):
            for s in (-1., 0., 1., 7.):
                b = lambda q: 1.+h*np.sin(q)
                diff = (b(s+D)**2-b(s)**2)/(D*h)
                deriv = 2*b(s)*np.cos(s)
                rhs = lambda v, y: np.array([2*(1-v/D)*b(s+v)*np.sin(s+v)])
                corr = solve_ivp(rhs, (0.,D), [0.], rtol=1.e-11, atol=1.e-13)
                assert abs(diff+corr.y[0,-1]-deriv) < D*h+1.e-9
    print("vertical parallel averaging and curvature sign, 48 warped metrics")


if __name__ == "__main__":
    flux()
    ellipticity()
    mean_transport()
