"""Independent finite tests for conditional entropy of a centered hierarchy."""

from fractions import Fraction as Q
from itertools import product
from math import log
import numpy as np
import scipy.special as sc

from entropy_rate_checks import b, h


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def coeffs(ell):
    # E_i summed over ell depths. The t=0 summand below means the limiting
    # polynomial after the outer factor 4^-k has been removed.
    terms = []
    for k in range(ell):
        t = Q(1, 4**k)
        vals = [sum(c*t**j for j, c in enumerate(poly))
                for poly in [b(0), b(1), b(2), h(0), h(1)]]
        A, B, C, D, E = vals
        check(min(vals) >= 0 and A+2*B+2*C == 1 and D+2*E == 1, 'unit mass')
        check(A-2*(B+C) >= Q(1, 10) and D-2*E >= Q(1, 3), 'elliptic lower bound')
        terms.append(vals+[t])
    return np.asarray(terms, float)


def getweights(ell):
    w = {}
    for r in range(3):
        for p in range(4):
            w[r, p] = sum(z[r]*z[3]**(3-p)*z[4]**p*z[5] for z in coeffs(ell))
    return w


def box(R, ell):
    vertices = list(product(range(R), repeat=4))
    ids = {x: i for i, x in enumerate(vertices)}
    def step(x, j):
        return tuple(a+(k == j) for k, a in enumerate(x))
    edges = [(x, j) for x in vertices for j in range(4) if x[j]+1 < R]
    n, m = len(vertices), len(edges)
    r = m-n+1
    grad = np.zeros((m, n))
    C = np.zeros((m, m))
    w = getweights(ell)
    for i, (x, j) in enumerate(edges):
        grad[i, ids[x]], grad[i, ids[step(x, j)]] = -1, 1
        for k, (y, d) in enumerate(edges):
            if d != j:
                continue
            delta = [abs(x[a]-y[a]) for a in range(4)]
            if max(delta[a] for a in range(4) if a != j) <= 1 and delta[j] <= 2:
                C[i, k] = w[delta[j], sum(delta)-delta[j]]
    ev = np.linalg.eigvalsh(C)
    check(ev.min() >= 1-1.e-10 and ev.max() <= 4/3+1.e-10, 'compressed ellipticity')
    g = grad[:, 1:]
    L = grad.T@np.linalg.solve(C, grad)
    ln = np.linalg.eigvalsh(grad.T@grad)
    wl = np.linalg.eigvalsh(L)
    check(np.all(wl <= ln+1.e-9) and np.all(wl >= .75*ln-1.e-9), 'Neumann comparison')
    expected = sum(np.log(ev))+sum(np.log(wl[1:]))-log(n)
    check(abs(np.linalg.slogdet(C)[1]+np.linalg.slogdet(L[1:, 1:])[1]-expected) < 1.e-9,
          'cofactor exponent')
    # Contrast the spurious extensive error from deleting the cofactor.
    check(abs(sum(np.log(ev))-expected) > .5*n, 'gauge Jacobian foil')
    for reverse in [True, False]:
        tree = []
        for i, (x, j) in enumerate(edges):
            y = step(x, j)
            axes = [k for k, t in enumerate(y) if t]
            if j == (max(axes) if reverse else min(axes)):
                tree.append(i)
        free = [i for i in range(m) if i not in tree]
        check(len(free) == r and abs(abs(np.linalg.det(g[tree]))-1) < 1.e-10, 'tree minor')
        cycles = np.eye(m)[free]-g[free]@np.linalg.solve(g[tree], np.eye(m)[tree])
        check(np.max(abs(cycles@grad)) < 1.e-11, 'kills gradient')
        actual = np.linalg.slogdet(cycles@C@cycles.T)[1]
        check(abs(expected-actual) < 1.e-8, 'fundamental cycle determinant')
        # Arbitrary link-correlated gradient additions must drop out.
        rng = np.random.default_rng(37009+R)
        M = np.eye(m)+grad@rng.normal(size=(n, m))
        check(np.max(abs(cycles@M-cycles)) < 1.e-11, 'connector cancellation')
    print('open cube vertices, free edges, depth, log det per vertex', n, r, ell, expected/n)


def entropy_differences():
    # Shifted-grid finite diagnostic of H_l-H_noise. Use exact mask formulas
    # for truncations, all comparisons pointwise on this grid.
    q = np.pi*(np.arange(16)+.5)/16
    x = np.array(np.meshgrid(*([np.cos(q)]*4))).reshape(4, -1)
    s = 2-2*x
    links = np.zeros_like(x)
    fs = []
    for A, B, C, D, E, t in coeffs(25):
        X = D+2*E*x
        links += t*(A+2*B*x+2*C*(2*x*x-1))*(X.prod(axis=0)/X)
        fs.append(links.prod(axis=0)*np.sum(s/links, axis=0))
    prev = np.inf
    for k in range(1, 10):
        y = 1.5*np.log(fs[-1]/fs[k-1])
        check(y.min() >= 4.5*np.log1p(4.**(-k)/270) and y.max() <= 6.*4.**(-k),
              'finite decay bracket')
        check(y.mean() < prev, 'depth ordering')
        print('depth, mean increment, increment times 4^depth', k, y.mean(), 4**k*y.mean())
        prev = y.mean()


def spherical_entropy():
    # One conditional noise draw at a deterministic input. Vary signal length
    # to see why a small-norm event needs to be charged even when the final
    # precision has the prescribed order.
    gamma = 8.
    target = 1.5*log(2*np.pi*np.e/gamma)-log(2*np.pi**2)
    def entropy(B, m):
        k = B*gamma*m
        if k == 0:
            return 1.5*log(B)
        return log(2*sc.ive(1, k)/k)+k*(1-sc.ive(2, k)/sc.ive(1, k))+1.5*log(B)
    errs = [abs(entropy(2.**k, 1)-target) for k in range(4, 17)]
    check(all(a > b for a, b in zip(errs, errs[1:])) and errs[-1] < 2.e-6,
          'spherical entropy normalization')
    check(entropy(2.**16, 0) > target+10, 'zero-mean foil')
    # A tensor product Gaussian with a nuisance common orientation can differ
    # from its conditional entropy. The constant-rank log determinant cost
    # divided by the number of entries vanishes, unlike a fresh orientation
    # assigned independently at every site.
    gaps = [.5*log(1+v)/v for v in [1, 16, 256, 4096, 65536]]
    check(gaps[-1] < .0001 and gaps[0] > .3, 'common vs independent shift')
    print('centered one-link entropy residuals', errs[0], errs[-1])


if __name__ == '__main__':
    entropy_differences()
    spherical_entropy()
    for R in [2, 3, 4]:
        for ell in [1, 4]:
            box(R, ell)
