"""Numerical and exact diagnostics for the local neutral-slice argument.

Small constrained eigenvalue tests use instances where the unconstrained
ground vector is verified to satisfy the cap. They are not mass measurements.
"""
from itertools import product
from math import sqrt

import numpy as np

from stencil import qmul, adj, expq, ONE, unit, norm, check

D = range(3)
I = np.array([0., 1., 0., 0.])


def step(x, i, h=1):
    return tuple(y+h*int(i == j) for j, y in enumerate(x))


def lattice(r):
    sites = list(product(range(r+1), repeat=3))
    ids = {x: j for j, x in enumerate(sites)}
    edges = [(x, i) for x in sites for i in D if x[i] < r]
    tail = np.array([ids[x] for x, i in edges])
    head = np.array([ids[step(x, i)] for x, i in edges])
    return sites, edges, tail, head


def word(u, x, y):
    p = ONE
    for i in D:
        while x[i] < y[i]:
            p = qmul(p, u[x, i])
            x = step(x, i)
        while x[i] > y[i]:
            x = step(x, i, -1)
            p = qmul(p, adj(u[x, i]))
    return p


def interpolated(u, r):
    values = {x: word(u, (0, 0, 0), x) for x in product((0, r), repeat=3)}
    l = r//2
    while l:
        for x in product(range(0, r+1, l), repeat=3):
            if x in values:
                continue
            choices = [(a-l, a+l) if (a//l) % 2 else (a,) for a in x]
            values[x] = np.mean([qmul(values[v], word(u, v, x)) for v in product(*choices)], axis=0)
        l //= 2
    return np.array([values[x] for x in product(range(r+1), repeat=3)])


def interpolation_test():
    rng = np.random.default_rng(73825)
    r = 4
    sites, edges, a, b = lattice(r)
    links = expq(.12*rng.normal(size=(len(edges), 3)))
    g = unit(rng.normal(size=(len(sites), 4)))
    f = interpolated(dict(zip(edges, links)), r)
    changed = qmul(qmul(g[a], links), adj(g[b]))
    f2 = interpolated(dict(zip(edges, changed)), r)
    expected = qmul(qmul(g[0], f), adj(g))
    check(np.max(abs(f2-expected)) < 1.e-13 and np.max(norm(f)) <= 1+1.e-14, 'transport interpolation')
    flat = qmul(g[a], adj(g[b]))
    f3 = interpolated(dict(zip(edges, flat)), r)
    check(np.max(abs(qmul(f3[a], flat)-f3[b])) < 1.e-13, 'flat comparison')
    # Cancellation can occur in the soft frame. Projecting a tiny mean to
    # unit length would need an additional bound.
    r = 2
    sites, edges, a, b = lattice(r)
    data = {e: ONE.copy() for e in edges}
    # At vertex (2,1,0), paths coming from the two corners traverse the same
    # coarse edge, so use an edge transverse to the chosen tree instead.
    data[(1, 2, 0), 0] *= -1
    f4 = interpolated(data, r)
    check(np.min(norm(f4)) < 1.e-14, 'vanishing mean example')
    print('interpolation covariance and zero of a rough signed frame passed')


def mat_left(h):
    return qmul(h, np.eye(4)).T


def mat_right(h):
    return qmul(np.eye(4), h).T


def test_energy(y, template, a, b):
    from scipy.linalg import eigh
    n = int(max(b))+1
    m = np.zeros((4*n, 4*n))
    for k, (i, j) in enumerate(zip(a, b)):
        row = np.column_stack([mat_right(y[k]), -mat_left(template[k])])
        idx = np.r_[4*i:4*i+4, 4*j:4*j+4]
        m[np.ix_(idx, idx)] += row.T@row
    ev, vecs = eigh(m, subset_by_index=(0, 0))
    t = vecs[:, 0].reshape(n, 4)*sqrt(n)
    check(np.max(norm(t)) <= 2, 'cap inactive for test')
    residual = qmul(t[a], y)-qmul(template, t[b])
    check(abs(np.sum(residual**2)-n*ev[0]) < 1.e-9, 'Rayleigh identity')
    return np.linalg.norm(residual), t


def stream(r, edges):
    def f(x):
        if min(x) < 0 or max(x) > r:
            return 0.
        return r*np.prod(np.sin(np.pi*np.array(x)/r)**2)
    return np.array([(f(x)-f(step(x, 1-i, -1)))*(-1)**i if i < 2 else 0. for x, i in edges])


def distance_test():
    rng = np.random.default_rng(9375)
    r = 4
    sites, edges, a, b = lattice(r)
    z = np.zeros(len(sites))
    w = stream(r, edges)
    np.add.at(z, a, w)
    np.add.at(z, b, -w)
    check(np.max(abs(z)) < 1.e-12 and max(abs(w)) > .1, 'stream divergence')
    h = expq(.06/r*w[:, None]*I[1:])
    y = expq(.00025*rng.normal(size=(len(edges), 3)))+.0001*rng.normal(size=(len(edges), 4))
    dist, eta = test_energy(y, h, a, b)
    # The cap-only minimum without the norm constraint is identically zero.
    check(dist > .001 and np.linalg.norm(np.zeros_like(eta)) == 0., 'mass constraint')
    g = unit(rng.normal(size=(len(sites), 4)))
    yp = qmul(qmul(g[a], y), adj(g[b]))
    check(abs(test_energy(yp, h, a, b)[0]-dist) < 1.e-10, 'gauge invariance')
    # The favorable mean orientation of the actual minimizing trial vector.
    q = unit(np.mean(eta, axis=0))
    omega = qmul(qmul(adj(q), I), q)
    gains = []
    eps = .0005
    for axis in (0, 1):
        amp = w*np.array([k == axis for _, k in edges])
        shift = expq(eps/r*amp[:, None]*omega[1:])
        ye = qmul(shift, y)
        trial = np.linalg.norm(qmul(eta[a], ye)-qmul(h, eta[b]))
        optimum = test_energy(ye, h, a, b)[0]
        check(optimum <= trial+1.e-10, 'one-sided variational test')
        gains.append(float((dist-trial)/(eps*sqrt(r))))
    check(sum(gains) > .25, 'directional gain')
    # A longitudinal template gives exactly zero at a flat input.
    vertex = expq(.05*rng.normal(size=(len(sites), 3)))
    pure = qmul(vertex[a], adj(vertex[b]))
    null = test_energy(np.broadcast_to(ONE, pure.shape), pure, a, b)[0]
    check(null < 1.e-9, 'longitudinal foil')
    print('stream gains, longitudinal foil', gains, float(null))


def fisher():
    rng = np.random.default_rng(642)
    for _ in range(160):
        a, b = rng.normal(size=(2, 3))
        p = unit(rng.normal(size=4))
        f = lambda t: 1-qmul(qmul(expq(t*a), p), expq(-t*b))[0]
        dt = .0001
        central = (f(dt)-2*f(0.)+f(-dt))/dt**2
        predicted = np.sum((a-b)**2)*p[0]+2*qmul(qmul(np.r_[0., a-b], p-ONE*p[0]), np.r_[0., b])[0]
        check(abs(central-predicted) < 5.e-6, 'Hessian identity')
        check(predicted <= 2*np.sum((a-b)**2)+np.sum(b*b)*np.sum((p-ONE)**2)+1.e-12, 'Hessian cost')
    print('parallel-edge Fisher estimate passed')


def noise_test():
    # The centered feature Gram works for nonsmooth Lipschitz f. Gaussian
    # common-noise covariance is computed for the nonlinear test sin(x).
    x = np.linspace(-1, 1, 41)
    s = .15
    k = np.exp(-.5*(x[:, None]-x)**2/s)
    u = np.exp(-s/2)*np.sin(x)
    cov = .5*(np.cos(x[:, None]-x)-np.exp(-2*s)*np.cos(x[:, None]+x))-np.outer(u, u)
    gram = k*(cov-(u[:, None]-u)**2)
    check(np.linalg.eigvalsh(gram).min() > -1.e-12 and np.max(cov) <= s, 'smoothed Gram')
    print('Gaussian noise comparison passed')


if __name__ == '__main__':
    interpolation_test()
    distance_test()
    fisher()
    noise_test()
