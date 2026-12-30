"""Tests for a curvature correction to the centered link derivative.
Use the charged sector of Abelian backgrounds to test the exact nonlinear
stencil on a periodic magnetic field and an independent flat gradient test.
"""
from itertools import product, permutations
from fractions import Fraction
import numpy as np
from scipy.sparse.linalg import LinearOperator, cg
from lacunary_checks import paths
from stencil import check


def neighbors(a, axis, shift=1):
    return np.roll(a, -shift, axis=axis)


def word(U, seq):
    n = len(U)//2
    idx = 2*np.indices((n, n))
    P = np.ones((n, n), dtype=complex)
    records = []
    for mu, s in seq:
        if s < 0:
            idx[mu] -= 1
        x, y = idx % (2*n)
        f = U[x, y, mu]
        if s < 0:
            P = P*f.conj()
        records.append((x, y, mu, s*P**2))
        if s > 0:
            P = P*f
            idx[mu] += 1
    return P, records


def output(U):
    Y = []
    for mu in range(2):
        m = sum(float(p)*word(U, seq)[0] for p, seq in paths(mu))
        Y.append(m/abs(m))
    return np.stack(Y, axis=-1)


def vertical(U, f):
    return np.stack([f-U[..., i]**2*neighbors(f, i) for i in range(2)], axis=-1)


def divergence(U, b):
    return sum(b[..., i]-neighbors(U[..., i].conj()**2*b[..., i], i, -1)
               for i in range(2))


def pull(U, b, remove_vertical=True):
    Y = output(U)
    out = np.zeros_like(U)
    for mu in range(2):
        P = [(float(p),)+word(U, seq) for p, seq in paths(mu)]
        mean = sum(p*f for p, f, _ in P)
        for p, f, records in P:
            k = p*f/mean*b[..., mu]
            for x, y, i, sigma in records:
                out[x, y, i] += k*sigma.conj()
    if remove_vertical:
        div = divergence(Y, b)
        for z in product((-1, 0, 1), repeat=2):
            seqs = tuple(permutations((i, s) for i, s in enumerate(z) if s))
            p = 2.**(-2-len(seqs[0]))/len(seqs)
            for seq in seqs:
                for x, y, i, sigma in word(U, seq)[1]:
                    out[x, y, i] -= p*div*sigma.conj()
    return out


def mag2(a):
    return np.vdot(a, a).real


def spin(U, b):
    F = (U[..., 0]*neighbors(U[..., 1], 0)*
         neighbors(U[..., 0], 1).conj()*U[..., 1].conj())
    return (F.imag*(b[..., 0].conj()*b[..., 1]).imag).sum()


def qmetric(U, b, coeff=-4./3):
    return mag2(b)+coeff*spin(U, b)


def roughness(Y, b):
    return sum((3./16 if i == j else 1./8)*mag2(
        b[..., i]-Y[..., j]**2*neighbors(b[..., i], j))
               for i in range(2) for j in range(2))


def magnet(n):
    v = 2*np.pi/n
    a = v/4
    F = np.ones((2*n, 2*n, 2), dtype=complex)
    F[..., 1] = np.exp(1j*a*np.arange(2*n)[:, None])
    F[-1, :, 0] = np.exp(-1j*(2*n*a)*np.arange(2*n))
    Y = output(F)
    x, y = np.indices((n, n))
    check(abs(Y[..., 0]-1).max() < 5.e-12, 'periodic seam')
    check(abs(Y[..., 1]-np.exp(1j*v*x)).max() < 5.e-12, 'coarse flux')
    x = x-n//2
    y = y-n//2
    # For n even the coarse charged field at the translated origin
    # sees the same adjoint holonomy.
    h = np.exp(-.5*v*(x*x+y*y)-1j*v*x*y)
    b0 = np.stack([h, -1j*h], axis=-1)
    b0 /= np.sqrt(mag2(b0))
    def gram(vec):
        return divergence(Y, vertical(Y, vec.reshape(n, n))).ravel()
    L = LinearOperator((n*n,)*2, matvec=gram, dtype=complex)
    phi, info = cg(L, divergence(Y, b0).ravel(), atol=1.e-13, rtol=1.e-11)
    check(info == 0, 'magnetic projection')
    b = b0-vertical(Y, phi.reshape(n, n))
    b /= np.sqrt(mag2(b))
    check(mag2(divergence(Y, b)) < 1.e-20, 'co-closedness')
    t = pull(F, b)
    check(mag2(divergence(F, t)) < 1.e-19, 'exact pullback')
    gain = (mag2(t)-1)/v
    corr = (qmetric(F, t)-qmetric(Y, b))/v
    wrong = (qmetric(F, t, 4./3)-qmetric(Y, b, 4./3))/v
    grad = roughness(Y, b)/v
    coeff = -(mag2(t)-1+roughness(Y, b))/(spin(F, t)-spin(Y, b))
    print('n, uncorrected, corrected, wrong sign, diffusion, fitted coefficient',
          n, *np.round([gain, corr, wrong, grad, coeff], 8))
    check(gain > .05 and corr < -.1 and wrong > gain, 'Landau signs')
    return gain, corr, wrong, grad, coeff


def irreducible_test():
    from spatial_checks import links, center, variation
    from stencil import qmul, adj, expq
    n = 16
    v = 2*np.pi/n
    a = v/4
    F = np.ones((2*n, 2*n, 2), dtype=complex)
    F[..., 1] = np.exp(1j*a*np.arange(2*n)[:, None])
    F[-1, :, 0] = np.exp(-1j*(2*n*a)*np.arange(2*n))
    X = links((2*n, 2*n, 8))
    X[..., :2, 0] = F[:, :, None].real
    X[..., :2, 3] = F[:, :, None].imag
    X[..., 2, :] = expq(np.array([1.e-3, 0., 0.]))
    Y = center(X)
    check(abs(Y[..., :2, 1:3]).max() < 1.e-12, 'unbroken planar subgroup')
    check(abs(Y-Y[:, :, :1]).max() < 1.e-12, 'spectator invariance')
    A = Y[:, :, 0, :2, 0]+1j*Y[:, :, 0, :2, 3]
    x, y = np.indices((n, n))
    h = np.exp(-.5*v*((x-n//2)**2+(y-n//2)**2)-1j*v*(x-n//2)*(y-n//2))
    b0 = np.stack([h, -1j*h], axis=-1)
    def gram(vec):
        return divergence(A, vertical(A, vec.reshape(n, n))).ravel()
    op = LinearOperator((n*n,)*2, matvec=gram, dtype=complex)
    phi, info = cg(op, divergence(A, b0).ravel(), atol=1.e-13, rtol=1.e-11)
    check(info == 0, 'projection on perturbed field')
    b = b0-vertical(A, phi.reshape(n, n))
    b /= np.sqrt(mag2(b))
    check(mag2(divergence(A, b)) < 1.e-20, 'co-closedness after perturbation')
    g = Y[1, 1, 0, 2]
    H = qmul(qmul(g,g), qmul(g,g))
    P = qmul(qmul(Y[1, 1, 0, 0], Y[2, 1, 0, 1]),
             adj(qmul(Y[1, 1, 0, 1], Y[1, 2, 0, 0])))
    comm = np.linalg.norm(qmul(H,P)-qmul(P,H))
    check(comm > 1.e-5, 'noncommuting holonomies')
    t = pull(F, b)
    w = np.zeros(X.shape[:-1]+(3,))
    w[..., :2, 0] = t[:, :, None].real
    w[..., :2, 1] = t[:, :, None].imag
    B = np.zeros(Y.shape[:-1]+(3,))
    B[..., :2, 0] = b[:, :, None].real
    B[..., :2, 1] = b[:, :, None].imag
    low = 2.*np.vdot(variation(X, w), B)**2/(mag2(w)*mag2(B))
    check(low > 1.05, 'irreducible normalized scalar derivative gain')
    print('3D irreducible commutator, derivative norm squared lower bound', comm, low)


def parity():
    # Each translated 2x2 strip of a pair of opposite connector shifts
    # has equal first-order mass in every parity class.
    for d in [2, 3, 4]:
        for mu, nu in permutations(range(d), 2):
            strip, face = {}, {}
            for z in product((-1, 0, 1), repeat=d):
                w = Fraction(1, 2**(d+sum(map(abs, z))))
                for a, b in product(range(2), repeat=2):
                    i = list(z)
                    i[mu] += a
                    i[nu] += b
                    ix = tuple(k%2 for k in i)
                    face[ix] = face.get(ix, 0)+w
                    if z[nu] == -1:
                        strip[ix] = strip.get(ix, 0)+w
            check(set(strip.values()) == {Fraction(1, 2**d)}, 'strip parity')
            check(set(face.values()) == {Fraction(4, 2**d)}, 'face parity')
            check(len(strip) == len(face) == 2**d, 'all parities')
    print('exact parities of all signed strips and face masks passed')


def gauges():
    rng = np.random.default_rng(24)
    n = 7
    x = np.exp(.3j*rng.normal(size=(2*n, 2*n, 2)))
    b = rng.normal(size=(n,n,2))+1j*rng.normal(size=(n,n,2))
    y = output(x)
    phi = np.exp(1j*rng.normal(size=(2*n, 2*n)))
    g = np.stack([phi*neighbors(phi, i).conj() for i in range(2)], axis=-1)
    z = phi[::2, ::2]
    v = pull(x, b)
    u = pull(x*g, z[..., None]**2*b)
    check(abs(u-v*phi[..., None]**2).max() < 1.e-12, 'gauge equivariance')
    f = rng.normal(size=(2*n, 2*n))+1j*rng.normal(size=(2*n, 2*n))
    a = np.vdot(vertical(x, f), pull(x, b, False))
    c = np.vdot(vertical(y, f[::2, ::2]), b)
    check(abs(a-c) < 1.e-11, 'vertical identity')
    print('gauge and vertical tests passed')


if __name__ == '__main__':
    parity()
    gauges()
    irreducible_test()
    for k in [16, 32, 64, 128, 256]:
        val = magnet(k)
    check(np.max(abs(np.array(val)-[3/16, -5/16, 11/16, 5/16, -4/3])) < .025,
          'weak flux asymptotics')
