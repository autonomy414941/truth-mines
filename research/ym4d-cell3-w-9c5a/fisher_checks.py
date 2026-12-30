"""Finite checks for the adapted score comparison, including noncommuting derivatives."""
from functools import lru_cache
from itertools import combinations, product
import numpy as np

from stencil import D, ONE, adj, check, expq, qmul, unit, average
from gaussian_checks import symbol


def haar_score():
    # Hopf coordinates with normalized Haar. D_i q = e_i q and
    # D_j D_i q = e_i e_j q. No Christoffel terms in the first divergence.
    u, wt = np.polynomial.legendre.leggauss(18)
    u, wt = (u+1)/2, wt/2
    angle = 2*np.pi*np.arange(32)/32
    U, X, Y = np.meshgrid(u, angle, angle, indexing='ij')
    q = np.stack([np.sqrt(U)*np.cos(X), np.sqrt(U)*np.sin(X),
                  np.sqrt(1-U)*np.cos(Y), np.sqrt(1-U)*np.sin(Y)], -1).reshape(-1, 4)
    basis = np.eye(4)[1:]
    first = qmul(basis, q[:, None, :])
    second = qmul(basis[None, :, None, :], first[:, None, :, :])
    rng = np.random.default_rng(9387)
    mat = rng.normal(size=(4, 3))
    b = np.array([-.8, -.4, .6, -1.])
    weights = np.repeat(wt, angle.size**2)*np.exp(-q@b)
    weights /= weights.sum()
    a, da = q@mat, first@mat
    score = np.einsum("ni,ni->n", a, first@b) - da.trace(axis1=1, axis2=2)
    hess = np.einsum("ni,nj,nij->n", a, a, second@b)
    correction = np.einsum("nij,nji->n", da, da)
    bracket = np.einsum("nj,njii->n", a, (second-second.swapaxes(1, 2))@mat)
    var, approx, err = [float(weights@x) for x in (score**2, hess+correction, bracket)]
    check(abs(weights@score) < 1.e-12 and abs(var-approx-err) < 1.e-11, 'Haar IBP')
    check(abs(err) > .1, 'omitting the commutator is unsafe')
    print('Haar score variance, Hessian plus reciprocal pairs, commutator', var, approx, err)


def visits(d):
    from scipy.sparse import coo_matrix
    @lru_cache(None)
    def path(x, l):
        choices = [(0, 0, 0, 0)] if l == d else list(product(
            *([a-l, a+l] if (a//l) % 2 else [a] for a in x)))
        p = {}
        for z in choices:
            if l != d:
                for y, val in path(z, 2*l).items():
                    p[y] = p.get(y, 0.)+val/len(choices)
            v = list(z)
            for i in D:
                while v[i] != x[i]:
                    s = 1 if v[i] < x[i] else -1
                    if s < 0:
                        v[i] -= 1
                    y = tuple(v)
                    p[y] = p.get(y, 0.)+1./len(choices)
                    if s > 0:
                        v[i] += 1
        return p
    labels = {x: i for i, x in enumerate(product(range(d+1), repeat=4))}
    rows, cols, vals = [], [], []
    for x in labels:
        for y, val in path(x, 1).items():
            rows.append(labels[x])
            cols.append(labels[y])
            vals.append(val)
    n = len(labels)
    P = coo_matrix((vals, (rows, cols)), (n, n)).tocsr()
    return np.array([P.diagonal().sum(), P.multiply(P.T).sum(), P.sum()])/n


def dyadic_tests():
    for d in (2, 4, 8):
        p = visits(d)
        check(max(p[:2]) < 15 and p[2] >= 2*d, 'reciprocal visits vs total')
        print('grid', d, 'mean self, reciprocal, total', p)
    for k in (3, 12, 24, 100, 280):
        # Normalized reciprocal bound sum over d,d' >= r.
        val = sum(2.**(r-3*max(i, j)) for r in range(k+1)
                  for i in range(r, k+1) for j in range(r, k+1))
        check(val <= 2.1, 'reciprocal majorant')
        # alpha=2/3, 2*alpha>1 for the nonlinear remainder
        for j in range(k+1):
            t = 2.**(j-k)
            ratio = sum(2.**(j-i)*2.**(4*(i-k)/3) for i in range(j))/t**(2/3)
            check(ratio < 4., 'nonlinear exit bootstrap')
        # Failure at t costs t^-2 and there are O(t^-4) cones to union bound.
        prob = sum(2.**(6*j-10*2.**(2*j/3)) for j in range(min(k+1, 20)))
        check(prob < .003, 'first exit cost')
    print('reciprocal geometric bound', val, 'weighted exceptional bound', prob)


def rotation_test():
    rng = np.random.default_rng(84)
    shape = (4,)*4+(4, 3)
    a, w = rng.normal(size=shape), rng.normal(size=shape)
    def deriv(u):
        eps = 2.e-6
        M = average(u)
        z = [average(qmul(expq(sign*eps*w), u)) for sign in (1, -1)]
        dm = (z[0]-z[1])/(2*eps)
        v = qmul((unit(z[0])-unit(z[1]))/(2*eps), adj(unit(M)))
        v[..., 0] = 0.
        radial = np.sum(dm*unit(M), axis=-1, keepdims=True)*unit(M)
        check(np.max(abs(dm-qmul(v, M)-radial)) < 1.e-9, 'exact angular cancellation')
        return v
    C = deriv(expq(0*a))
    errs = [float(np.max(abs(deriv(expq(x*a))-C))) for x in (.05, .0125, .003125)]
    check(errs[0] > .01 and errs[-1] < errs[0]/10, 'linear perturbation')
    print('mean-direction errors using flat instead of adapted controls', errs)


def duality():
    rng = np.random.default_rng(359)
    bad = []
    for q in [rng.uniform(-3., 3., 4) for _ in range(8)]+[np.array([.002, 0., 0., 0.])]:
        h = np.expm1(1j*q)
        D1 = np.array([h[i]*np.eye(4)[j]-h[j]*np.eye(4)[i] for i, j in combinations(D, 2)])
        for m in (1, 2, 4, 8):
            e, rho = symbol(q, m, 3.2)
            A = np.diag(1/e)
            H = A - np.outer(A@h, (A@h).conj()) / np.vdot(h, A@h)
            check(np.max(abs(H-D1.conj().T@np.diag(rho)@D1)) < 1.e-12, 'curl precision')
            cov = D1@np.diag(e)@D1.conj().T
            z = D1.conj().T@np.linalg.pinv(cov, hermitian=True)@D1
            check(np.max(abs(H-z)) < 1.e-11, 'Ward Schur complement')
            w = rng.normal(size=4)+1j*rng.normal(size=4)
            dual = H@w
            v = w-h*np.vdot(h, A@w)/np.vdot(h, A@h)
            check(abs(np.vdot(h, dual)) < 1.e-11 and
                  abs(np.vdot(v, A@v)-(2*np.vdot(w, dual).real-np.vdot(dual, e*dual))) < 1.e-10,
                  'polar minimization')
            bad.append(float(np.linalg.norm(A@h)))
    # A local normal reading alone does not fix the full conditional score.
    r = .93
    joint = np.array([[1., r], [r, 1.]])
    check(np.linalg.inv(joint)[0, 0] > 7 and max(bad) > .1, 'hidden information foil')
    print('Schur tests passed, hidden-variable Fisher factor', np.linalg.inv(joint)[0, 0])


if __name__ == '__main__':
    haar_score()
    dyadic_tests()
    rotation_test()
    duality()
