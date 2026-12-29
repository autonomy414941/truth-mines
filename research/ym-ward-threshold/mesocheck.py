#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent checks of Wilson curvature and ball observables on growing boxes.

Standalone Python with NumPy and SciPy. Tests do not supply large-b
thresholds or a renormalization group estimate.
"""
import json
from itertools import combinations, product
from math import exp, log, sqrt

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm, eigvalsh

rng = np.random.default_rng(121899)
pairs = list(combinations(range(4), 2))
o = (0,)*4


def check(truth, name):
    if not truth:
        raise ArithmeticError(name)


def step(x, j, z=1):
    return tuple(t+z*(k == j) for k, t in enumerate(x))


def face(x, i, j):
    return [(x, i), (step(x, i), j), (step(x, j), i), (x, j)]


def cube(r):
    # Differences of the periodic link Green function give the
    # compressed projection, including a finite zero-mode correction.
    L = 2*r
    vertices = list(product(range(r), repeat=4))
    edges = [(v, i) for v in vertices for i in range(4) if v[i]+1 < r]
    tree = np.array([not any(x[i+1:]) for x, i in edges])
    faces = [face(x, i, j) for x in vertices for i, j in pairs
             if max(x[i], x[j])+1 < r]
    d = np.zeros((len(faces), len(edges)))
    idx = {e: i for i, e in enumerate(edges)}
    for k, p in enumerate(faces):
        for e, u in zip(p, (1, 1, -1, -1)):
            d[k, idx[e]] = u
    D = d[:, ~tree]
    m = D.shape[1]
    check(m == 4*r**3*(r-1)-r**4+1, 'tree rank')
    A = D.T@D
    cov = np.linalg.inv(A)
    check(cov.diagonal().max() < 3*r+1.e-11, 'tree Green entries')
    P = D@cov@D.T
    spec = sum((2-2*np.cos(2*np.pi*np.arange(L)/L)).reshape(
        tuple(L if j == i else 1 for j in range(4))) for i in range(4))
    spec[o] = np.inf
    green = np.fft.ifftn(1/spec).real
    x = np.array([v for v, i in edges])
    k = np.array([i for v, i in edges])
    C = green[tuple((x[:, None]-x[None, :]).transpose(2, 0, 1))]
    C *= k[:, None] == k[None, :]
    Q = d@C@d.T
    check(np.max(abs(P@Q-Q)) < 1.e-10, 'subspace')
    least = eigvalsh(P-Q, subset_by_index=(0, 0))[0]
    check(least > -1.e-10, 'positive correction')
    loss = np.trace(P-Q)-len(faces)/2/L**4
    check(abs(loss-(2*r**3-3*r**2+1)) < 1.e-9, 'trace boundary')
    # Independent Hodge spectrum / matrix-tree determinant formula.
    k = np.array(vertices)
    lam = np.sum(2-2*np.cos(np.pi*k/r), axis=1)[1:]
    count = np.count_nonzero(k, axis=1)[1:]
    log_det = ((count-2)*np.log(lam)).sum()+4*log(r)
    check(abs(log_det-np.linalg.slogdet(A)[1]) < 3.e-9, 'tree determinant')
    return [r, m, float(loss), float(cov.diagonal().max()), float(least)]


# Unit quaternions as a real orthonormal copy of the fundamental SU(2).
def mul(a, b):
    a, b = np.broadcast_arrays(a, b)
    x = a[..., :1]*b[..., :1]-np.sum(a[..., 1:]*b[..., 1:], axis=-1, keepdims=True)
    y = a[..., :1]*b[..., 1:]+b[..., :1]*a[..., 1:]+np.cross(a[..., 1:], b[..., 1:])
    return np.concatenate([x, y], axis=-1)


def inverse(u):
    return u*np.array([1., -1., -1., -1.])


def qexp(v):
    t = np.linalg.norm(v, axis=-1, keepdims=True)
    return np.concatenate([np.cos(t), np.sinc(t/np.pi)*v], axis=-1)


def holonomy(B):
    return mul(mul(B[:, 0], B[:, 1]), inverse(mul(B[:, 3], B[:, 2])))


def boundary(r=3):
    # Simultaneously reflect along every coordinate of a tiling.
    L = 2*r
    coords = list(product(range(L), repeat=4))
    q = {(x, i): qexp(rng.normal(size=3)) for x in product(range(r), repeat=4)
         for i in range(4) if x[i]+1 < r}
    C = np.array([1., 0., 0., 0.])
    def edge(x, i, reflect):
        z = tuple(y % L for y in x)
        if z[i] % r == r-1:
            return C
        w = tuple((L-1-y if y >= r and reflect else y % r) for y in z)
        if reflect and z[i] >= r:
            return inverse(q[step(w, i, -1), i])
        return q[w, i]
    join = [face(x, i, j) for x in coords for i, j in pairs
            if x[i] % r == r-1 or x[j] % r == r-1]

    def array(reflected):
        return np.array([[edge(x, i, reflected) for x, i in path] for path in join])
    B = array(True)
    foil = np.max(np.linalg.norm(holonomy(array(False))-C, axis=1))
    raw = np.max(np.linalg.norm(holonomy(B)-C, axis=1))
    check(raw < 2.e-12 and foil > 1., 'alternating reflection')
    delta = 2.e-4
    v = rng.normal(size=(*B.shape[:-1], 3))
    u = qexp(delta*v/np.linalg.norm(v, axis=-1, keepdims=True))
    size = np.max(np.linalg.norm(holonomy(mul(B, u))-C, axis=1))/delta
    check(size < 4.00001, 'joining face')
    return [len(join), float(raw), float(foil), float(size)]


def gram(l):
    # An explicit noncommutative matrix word differentiated by multilinearity.
    n = 19
    words = qexp(rng.normal(size=(n, l, 3)))
    f = lambda u: u[:, 0, :] if u.shape[1] == 1 else mul(u[:, 0, :], f(u[:, 1:, :]))
    vals = f(words)
    b = 2.7
    K = np.exp(b*(words.reshape(n, -1)@words.reshape(n, -1).T-l))
    diff = np.sum((vals[:, None]-vals[None, :])**2, axis=-1)
    terms = np.zeros_like(K)
    for s in range(1, l+1):
        for I in combinations(range(l), s):
            for basis in product(np.eye(4), repeat=s):
                copy = words.copy()
                copy[:, I, :] = np.array(basis)
                fx = f(copy)
                terms += b**(-s)*fx@fx.T
    check(max(abs(terms.diagonal()-((1+4/b)**l-1))) < 2.e-10, 'word factor')
    ev = np.linalg.eigvalsh(K*(terms-diff))
    check(ev.min() >= -1.e-10, 'Gram kernel')
    return [l, float(ev[0]), float(terms[0, 0])]


def dynamics():
    # Independent SU(2) flow on the eight active links meeting the center.
    # All adjacent plaquettes are included. Check the chain rule by
    # integrating the group dynamics, never the linear prediction.
    active = sorted([(o, i) for i in range(4)] +
                    [(step(o, i, -1), i) for i in range(4)])
    paths = [face(step(step(o, i, a), j, b), i, j) for i, j in pairs
             for a, b in product((-1, 0), repeat=2)]
    E = active+sorted({e for p in paths for e in p}-set(active))
    A = len(active)
    path = np.array([[E.index(e) for e in p] for p in paths])
    c = np.array([1., 0., 0., 0.])
    tangent = np.zeros((3*A, len(E), 4))
    for k in range(3*A):
        tangent[k, k//3, k % 3+1] = 1.
    flags = np.zeros((3*A, len(E)), bool)
    for k in range(3*A):
        flags[k, k//3] = True
    T = .43

    def gradient(U):
        # Use product multilinearity. Inverse on a unit
        # quaternion is linear conjugation, also on variations.
        V = mul(tangent, U[None, :])
        mat = np.where(flags[:, :, None], V, U[None, :])
        W = holonomy(mat[:, path, :].reshape(-1, 4, 4)).reshape(3*A, -1, 4)
        hit = flags[:, path].any(axis=2)
        return (W*hit[:, :, None]).reshape(3*A, -1).T

    D = gradient(np.tile(c, (len(E), 1)))
    K = expm(-T*D@D.T)
    sample = rng.normal(size=(len(E), 3))
    data = []
    for b in (256., 4096., 65536.):
        U = qexp(sample/sqrt(b))
        f = lambda B: (holonomy(B[path])-c).ravel()*sqrt(b)
        z = f(U)

        def ode(t, w):
            X = U.copy()
            X[:A] = w[:-1].reshape(-1, 4)
            J = gradient(X)
            v = -J.T@f(X)
            u = np.column_stack([np.zeros(A), v.reshape(A, 3)])/sqrt(b)
            return np.r_[mul(u, X[:A]).ravel(), 2*(v@v)]
        ans = solve_ivp(ode, [0, T], np.r_[U[:A].ravel(), 0.],
                        rtol=1.e-10, atol=1.e-12, method='DOP853')
        check(ans.success, 'ODE')
        delta = 0.
        for u in ans.y.T:
            U[:A] = u[:-1].reshape(-1, 4)
            w = f(U)
            check(abs(w@w+u[-1]-z@z) < 3.e-7, 'dissipation')
            delta = max(delta, np.linalg.norm(gradient(U)-D, 2))
        error = np.linalg.norm(f(U)-K@z)
        check(error < 2*delta*sqrt(T)*np.linalg.norm(z), 'flow comparison experiment')
        data.append([b, float(error), float(error*sqrt(b))])
    check(.65 < data[-1][-1]/data[0][-1] < 1.35, 'quadratic improvement')
    return data


def entropy():
    # A discrete analogue of the good/alternative comparison and
    # product marginal cost, with strong correlations between blocks.
    P = np.array([.4, .1, .5])
    E = np.array([.21, .39, 1.8])
    Q0 = P[:2]*np.exp(-E[:2])
    Z0 = Q0.sum()
    Q = np.r_[.5*Q0/Z0, .5]
    n = 4
    a = np.array(list(product(range(3), repeat=n)))
    phi = np.sum(abs(a-np.roll(a, 1, axis=1)), axis=1)*2.3
    v = np.prod(P[a], axis=1)*np.exp(-E[a].sum(axis=1)-phi)
    Z = v.sum()
    p = v/Z
    logp = np.log(p/np.prod(Q[a], axis=1))
    marked = -log(Z)+n*log(2)-phi-E[a].sum(axis=1)
    marked += np.where(a < 2, log(Z0)+E[a], log(P[2])).sum(axis=1)
    check(np.max(abs(logp-marked)) < 2.e-13, 'flag density')
    mu = np.bincount(a[:, 0], weights=p)
    D = p@logp
    marg = n*mu@np.log(mu/Q)
    cost = n*mu[:2]@np.log(mu[:2]/mu[:2].sum()/(Q0/Z0))
    check(D >= marg >= cost > 0., 'entropy hierarchy')
    return [float(D), float(marg), float(cost)]


def powers():
    # Exponents of b only. These are checks of the stated sufficient
    # powers, with strict room so logs do not determine the answer.
    out = []
    for g in (1/96, .0156, 1/50, .0624, .0626):
        raw = 8*g-1/8
        flow = max(2*g-1/8, 8*g-1/2)
        check((raw < 0) == (g < 1/64), 'bare power')
        check((flow < 0) == (g < 1/16), 'ball power')
        out.append([g, raw, flow])
    return out


if __name__ == '__main__':
    print(json.dumps(dict(cubes=[cube(r) for r in (2, 3, 4)], joins=boundary(),
                          gram=[gram(l) for l in (1, 2, 3, 4)], entropy=entropy(),
                          flow=dynamics(), powers=powers()), allow_nan=False, indent=2))
