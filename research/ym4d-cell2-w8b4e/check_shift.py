"""Quantitative winding-spin shift, exact and dense-matrix checks."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import exp, log
import numpy as np


def need(ok, *data):
    if not ok:
        raise ArithmeticError(data)


@lru_cache(None)
def fixed(js):
    n = Counter({0: 1})
    for j in js:
        new = Counter()
        for k, count in n.items():
            for a in range(abs(k-j), k+j+1, 2):
                new[a] += count
        n = new
    return n[0]


def fusion():
    def dim(x):
        return fixed(tuple(sorted(x)))
    strict = 0
    for x in product(range(5), repeat=6):
        old = dim(x)
        v = dim((x[0]+1, x[1]+1, *x[2:]))
        need(v >= old)
        strict += (v > old)
        need(dim((x[0]+1, *x[1:]))*old == 0)
    # The old channels are a subset when both labels rise, not for a
    # lone label or for an oppositely shifted pair.
    need(dim((0,)*6) == 1 and dim((1, 0, 0, 0, 0, 0)) == 0)
    need(dim((1, 1, 0, 0, 0, 0)) == 1 and dim((2, 0, 0, 0, 0, 0)) == 0)
    print("vertex tests", 5**6, "strict improvements", strict)


def loop_geometry():
    for l in range(3, 10):
        x = (0, 0, 0)
        path = {(i, 0, 0) for i in range(l)}
        hit = set()
        # Only plaquettes involving the first axis can meet this loop.
        for x in product(range(l), repeat=3):
            for i in (1, 2):
                y = tuple((v+(j == i)) % l for j, v in enumerate(x))
                if x in path or y in path:
                    hit.add((x, i))
        need(len(hit) == 4*l)
    print("four spatial plaquettes per shifted link")


def kinetic():
    # log-values from positive continued ratios with a remote zero tail.
    for b in (.02, .3, 1., 2.3, 10., 100., 1.e3):
        r = 0.
        v = []
        for k in range(10000, 0, -1):
            r = b/(2*(k+1)+b*r)
            v.append(r)
        v = np.array(v[::-1])
        h = np.r_[0., np.cumsum(-np.log(v[:-1]))]
        a = np.arange(len(v))
        need(np.all(v > 0) and np.all(v <= 1))
        need(np.all(-np.log(v) <= np.log1p((2*a+4)/b)+1.e-12))
        need(np.all(h >= a-np.e*b/2-1.e-12))
        for t in (.0001, .01, .3, 2., 20.):
            # An explicit upper from j <= H_j + e b/2 and t<=1.
            u = min(t, 1.)
            w = np.dot((a+1.)**2, np.exp(-.5*u*h))
            need(log(w) < np.e*b*u/4 + log(128/u**3)+1.e-11)
    print("70,000 adjacent ratios and kinetic pressure checks")


def matrix():
    # Hermitian compressions with M depending strongly on the shifted
    # coordinate. The remote component is intertwined exactly.
    rng = np.random.default_rng(8104512)
    def orth(n):
        x = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
        return np.linalg.qr(x)[0]

    def pos(n, bound):
        q = orth(n)
        return (q*np.exp(rng.uniform(-bound, bound, n)))@q.T.conj()
    tests = 0
    bad_concavity = bad_lift = 0
    for _ in range(160):
        m, n = rng.integers(2, 5, size=2)
        # Two parity sectors. Dimensions differ by a full remote factor.
        h = rng.uniform(0., 5., m*n)
        ell = rng.uniform(0., 3., m*n)
        hp = np.r_[h+ell, rng.uniform(0., 8., n)]
        j = np.eye((m+1)*n, m*n)
        b = rng.uniform(.03, 1.5)
        c = rng.uniform(.05, 1.5)
        u = pos(n, c/2)
        def density(dim):
            V = np.kron(np.eye(dim), u)
            return V @ pos(n*dim, b) @ V
        def transfer(e, M):
            k = np.exp(-e/2)
            return k[:, None]*M*k[None, :]
        x = transfer(h, density(m))
        y = transfer(hp, density(m+1))
        val, vec = np.linalg.eigh(x)
        cross = np.exp(-ell/2)
        z = cross[:, None]*x*cross[None, :]
        cp = j.T @ y @ j
        need(min(np.linalg.eigvalsh(cp-exp(-2*b)*z)) > -1.e-10)
        bad_lift += min(np.linalg.eigvalsh(cp-z)) < -1.e-7
        diag = (abs(vec)**2).T@ell
        need(np.all((abs(vec)**2).T@h <= b+c-np.log(val)+1.e-10))
        ev = np.linalg.eigvalsh(z)
        approx = val*np.exp(-diag)
        exact = np.linalg.eigvalsh(y)
        # Check all initial products including all-dimensional equality.
        bound = np.cumsum(np.log(ev[::-1]))-np.cumsum(np.log(np.sort(approx)[::-1]))
        need(min(bound) > -1.e-8 and abs(bound[-1]) < 1.e-8)
        # Using the diagonal arithmetic average inside a fractional power
        # instead would reverse the required inequality.
        false_lb = np.sum(np.sqrt(val*((abs(vec)**2).T@np.exp(-ell))))
        bad_concavity += (np.sum(np.sqrt(ev))+1.e-9 < false_lb)
        for t in (.03, .1, .5, 1., 1.4, 4., 10.):
            need(np.sum(ev**t) >= np.sum(approx**t)*(1-1.e-8))
            need(np.sum(exact**t) >= exp(-2*b*t)*np.sum(approx**t)*(1-1.e-8))
            tests += 1
    need(bad_lift > 100 and bad_concavity == 160)
    print("power comparisons", tests, "failed commutation", bad_lift,
          "wrong fractional Jensen", bad_concavity)


if __name__ == "__main__":
    fusion()
    loop_geometry()
    kinetic()
    matrix()
