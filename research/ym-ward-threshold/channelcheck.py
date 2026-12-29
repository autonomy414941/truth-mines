#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Standalone independent checks for Noisy Wilson transports and the physical rate.

Python, NumPy and SciPy. All checks run also with -O. Tests of the
finite formulas do not establish Wilson limits or screening hypotheses.
"""
import json
from itertools import combinations, product
from math import exp, log, log1p, pi, sqrt

import numpy as np
from scipy import sparse
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.special import log_ndtr, roots_hermitenorm, ive
from scipy.sparse.linalg import eigsh


rng = np.random.default_rng(311790)


def check(cond, label):
    if not cond:
        raise ArithmeticError(label)


def axes(x, i, jump=1):
    return tuple(a+jump*(k == i) for k, a in enumerate(x))


def pair(r):
    # Both trees remove the preceding r-1 edges of the distinguished path.
    # The last edge is now variable with a pin term of weight r^3.
    shape = (2*r, r, r, r)
    vv = set(product(*map(range, shape)))
    edges = {}
    for x in sorted(vv):
        for j in range(4):
            if axes(x, j) in vv:
                if x[j] % r == r-1 or any(x[j+1:]):
                    edges[(x, j)] = len(edges)
    row, col, val = [], [], []
    f = 0
    for x in sorted(vv):
        for i, j in combinations(range(4), 2):
            if axes(axes(x, i), j) not in vv:
                continue
            for e, s in [((x, i), 1), ((axes(x, i), j), 1),
                         ((axes(x, j), i), -1), ((x, j), -1)]:
                if e in edges:
                    row.append(f)
                    col.append(edges[e])
                    val.append(s)
            f += 1
    curl = sparse.csr_matrix((val, (row, col)), shape=(f, len(edges)))
    pin = edges[((r-1, 0, 0, 0), 0)]
    c = np.array([int(j == 0 and x[0] == r-1) for x, j in edges])
    check((curl@c == 0).all() and c[pin] == 1 and c@c == r**3, 'jump obstruction')
    diag = np.zeros(len(edges))
    diag[pin] = r**3
    m = r**4*(curl.T@curl)+sparse.diags(diag)
    if len(edges) == 1:
        lam = m[0, 0]
    else:
        lam = eigsh(m, k=1, sigma=0, which='LM', v0=rng.normal(size=len(edges)))[0][0]
    check(lam > 1.e-3 and lam < 1.000001, 'coercivity experiment')
    return float(lam)


def generators(n):
    # Anti-Hermitian orthonormal generators in the representation metric.
    out = []
    for i, j in combinations(range(n), 2):
        t = np.zeros((n, n), complex)
        t[i, j] = sqrt(n/2)
        out.extend((t-t.T, 1j*(t+t.T)))
    for i in range(1, n):
        d = np.zeros(n)
        d[:i], d[i] = 1, -i
        out.append(1j*np.diag(d)*sqrt(n/(d@d)))
    return np.array(out)


def group(n):
    g = generators(n)
    d = len(g)
    check(np.max(abs(np.einsum('aij,bij->ab', g.conj(), g).real/n-np.eye(d))) < 1.e-12,
          'metric')
    tolie = lambda a: np.einsum('a,aij->ij', a, g)
    unitary = lambda: expm(tolie(rng.normal(size=d)))
    W = unitary()
    data = W+.002*(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))
    loss = lambda a: -np.vdot(data, expm(tolie(a))@W).real/n
    z = rng.normal(size=d)*.003
    h = 2.e-4
    mat = np.empty((d, d))
    for i, e in enumerate(h*np.eye(d)):
        for j, f in enumerate(h*np.eye(d)):
            mat[i, j] = (loss(z+e+f)-loss(z+e-f)-loss(z-e+f)+loss(z-e-f))/(4*h*h)
    ev = np.linalg.eigvalsh(mat)
    check(.97 < ev[0] <= ev[-1] < 1.03, 'posterior pin')
    # A gauge rotation of all endpoints rotates the noisy observation law.
    x, a = [unitary() for _ in range(7)], [unitary() for _ in range(8)]
    v = np.linalg.multi_dot(x)
    y = np.linalg.multi_dot([a[i]@e@a[i+1].conj().T for i, e in enumerate(x)])
    check(np.linalg.norm(y-a[0]@v@a[-1].conj().T) < 1.e-12, 'open covariance')
    check(abs(np.vdot(data, v)-np.vdot(a[0]@data@a[-1].conj().T, y)) < 1.e-12,
          'likelihood')
    # Adjoint data cannot recover a full-representation center change.
    z = np.exp(2j*pi/n)*v
    err = max(np.linalg.norm(z@t@z.conj().T-v@t@v.conj().T) for t in g)
    check(err < 1.e-12 and np.linalg.norm(v-z) > 1, 'center sensitivity')
    return [float(ev[0]), float(ev[-1])]


def frame():
    def gram(x, y):
        a = x/np.linalg.norm(x)
        b = y-a*(a@y)
        b /= np.linalg.norm(b)
        return np.stack([a, b, np.cross(a, b)], axis=1)
    def forms(x, y):
        B = np.stack([x, y, np.cross(x, y)], axis=1)
        T = np.linalg.cholesky(B.T@B).T
        return B, T
    slopes = []
    X = np.array([1., 0., 0.])
    for i in range(1, 9):
        r = 10.**(-i)
        y = np.array([.12, r, 0.])
        u = np.array([0., 0., 1.])
        t = r/100000
        norm = np.linalg.norm(gram(X, y+t*u)-gram(X, y-t*u))/(2*t)
        slopes.append(r*norm)
    check(np.max(abs(np.array(slopes)-sqrt(2))) < 1.e-8, 'singular angular energy')
    err = []
    for _ in range(90):
        a, b, c, d = rng.normal(size=(4, 3))
        f, g = gram(a, b), gram(c, d)
        B, T = forms(a, b)
        C, U = forms(c, d)
        D = gram(*rng.normal(size=(2, 3)))
        R = np.linalg.solve(T.T, B.T@D@C)@np.linalg.inv(U)
        err.append(np.linalg.norm(R-f.T@D@g))
    check(max(err) < 2.e-11, 'smooth exact recovery')
    return float(max(err))


def kernels():
    # Normalized characters of SU(2): w_b coefficients are
    # 2*n*ive(n,b)/b, trivial one n=1. Compare the actual coefficients.
    ratios = []
    for b in (2, 8, 32, 128, 512):
        j = np.arange(1, 90)
        left = 2*j*ive(j, b)/b
        right = (4*ive(1, b/2)/b)*(4*j*ive(j, b/2)/b)
        check(np.all(left >= right), 'positive coefficient comparison')
        ratios.append(float(np.max(right/left)))
    return ratios


# Independent Gauss-Hermite computation for a non-Gaussian two-channel
# signal. W is Gaussian around h*C; use likelihoods in this coordinate.
signs = np.array(list(product((-1., 1.), repeat=2)))
pa = .5+.32*signs[:, 0]*signs[:, 1]+.06*signs[:, 0]
prior = np.array([.22, .18, .32, .28])
P = prior@pa


def posterior(h, nodes=54):
    x, w = roots_hermitenorm(nodes)
    a = np.stack(np.meshgrid(x, x), axis=-1).reshape(-1, 2)
    weights = np.outer(w, w).ravel()/(2*pi)
    # All channels have unit squared signal independent of the hidden label.
    probs = []
    for j in range(2):
        u = np.exp(np.outer(np.sqrt(h[j])*a[:, j], signs[:, j])-.5*h[j])
        probs.append(u)
    joint = probs[0]*probs[1]*prior[None, :]
    z = joint.sum(axis=1)
    def mean_cov(mass):
        q = mass/mass.sum(axis=1)[:, None]
        m = q@signs
        S = np.einsum('ni,ia,ib->nab', q, signs, signs)-m[:, :, None]*m[:, None, :]
        return m, S
    m, S = mean_cov(joint)
    F, V, Q, Q2 = 0, np.zeros(2), np.zeros((2, 2)), np.zeros((2, 2))
    for b, p in ((pa, P), (1-pa, 1-P)):
        r = joint*b
        zA = r.sum(axis=1)
        mA, SA = mean_cov(r)
        d = mA-m
        F += (weights*zA)@np.log(zA/(p*z))
        V += (weights*zA)@(d*d)
        Q += np.einsum('n,nab->ab', weights*zA, S*S-SA*SA)
        Q2 += np.einsum('n,nab->ab', weights*zA,
                        2*d[:, :, None]*d[:, None, :]*S-(S-SA)**2)
    check(np.max(abs(Q-Q2)) < 1.e-12, 'signed square cancellation')
    return float(F), V, Q


def identities():
    errs = []
    bad = False
    for t in (.05, .11, .19, .34, .52):
        # Smooth anisotropic precision ramp. Both the acceleration
        # and signed covariance term have nonzero contributions.
        h = lambda x: np.array([x**2+.07, x+.05*x**3])
        dh = lambda x: np.array([2*x, 1+.15*x**2])
        ddh = np.array([2, .3*t])
        s = 3.e-5
        F, V, Q = posterior(h(t))
        fp, vp, _ = posterior(h(t+s))
        fm, vm, _ = posterior(h(t-s))
        err = abs((fp-fm)/s-V@dh(t))
        err2 = np.max(abs((vp-vm)/(2*s)+Q@dh(t)))
        err3 = abs((vp@dh(t+s)-vm@dh(t-s))/(2*s)-ddh@V+dh(t)@Q@dh(t))
        errs.append(max(err, err2, err3))
        bad |= bool(Q[0, 1] < 0)
    check(max(errs) < 3.e-7 and bad, 'differential identities')
    return float(max(errs))


def gaussian():
    result = []
    for p in range(3, 16, 3):
        mu, nu = 10.**p, .8*10.**p
        N = lambda h: mu/(1+h*mu)+nu/(1+h*nu)
        V = lambda h: (mu-nu)/((1+h*mu)*(1+h*nu))
        # logarithmic coordinate resolves the short low-SNR transition
        T = log1p(2*mu)
        integral = lambda a, b, f: quad(lambda y: f(np.expm1(y)/mu)*exp(y)/mu,
                                        log1p(a*mu), log1p(b*mu), epsabs=1.e-24)[0]
        spike = integral(0, 2, N)
        v0 = integral(0, 1, V)
        v1 = integral(1, 2, V)
        tilt = integral(0, 1, lambda h: V(h+1))
        check(abs(v1/tilt-1) < 2.e-11, 'tilt')
        check(abs(spike-T-log1p(2*nu)) < 1.e-11, 'mode')
        check(v1/v0 >= 1/(1+2*mu), 'one power')
        result.append([p, spike, log(v0/v1)])
    return result


def parity():
    data = []
    for L in (32, 128, 512, 1024):
        M = 5*L**2
        h = 6*log(L)/M
        # Exact Gaussian sign-test error bounded also by the crude
        # exponential in the proof. T=1 and near degree 81.
        p = .025+1/L**2
        F = log(2)+p*log(p)+(1-p)*log1p(-p)
        simple = log(2*F/h)-log(4*M*L)+M/2-162
        full = log(2*F/h)-log(4*M*L)-log_ndtr(-sqrt(M))-162
        check(h < 1 and full >= simple and simple > .41*M, 'parity lower bound')
        data.append([L, simple, float(full)])
    return data


def fronts():
    minimum = 1.e10
    for beta, H in product([.6, .88, .994, .9999], [.05, 1., 10., 1000.]):
        v = 1.
        old = 0.
        for j in range(40):
            v = 1/(1/v+H)
            f = -.5*log1p(-beta**(2*(45-j))*(1-v))
            if old:
                minimum = min(minimum, beta**2*f/old)
            old = f
            v = 1-beta**2+beta**2*v
    check(minimum > 1-2.e-12, 'moving boundary lower')
    return float(minimum)


if __name__ == '__main__':
    print(json.dumps(dict(pin=[pair(r) for r in (1, 2, 3, 4)],
                          unitary=[group(n) for n in (2, 3, 4)],
                          reconstruction=frame(), kernels=kernels(),
                          posteriorResidual=identities(), mode=gaussian(),
                          parity=parity(), minimumScaledRatio=fronts()),
                     allow_nan=False, indent=2))
