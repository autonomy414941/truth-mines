"""Exact counts and stress tests for parallel paths on the four-dimensional lattice."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import sqrt


def check(test, cause):
    if not test:
        raise ArithmeticError(cause)


def segment(a, b):
    diff = [(i, v-u) for i, (u, v) in enumerate(zip(a, b)) if u != v]
    if not diff:
        return []
    check(len(diff) == 1, 'not a segment')
    axis, length = diff[0]
    check(length >= 0, 'decreasing connector')
    return [(tuple(x+j*int(i == axis) for i, x in enumerate(a)), axis) for j in range(length)]


def stage(n, u, v, p, h):
    # Axial coordinates x,y,z. The turn plane h is uniform on [p,2p).
    u0, v0 = p*u//n, p*v//n
    u1, v1 = 2*p*u//n, 2*p*v//n
    pts = [(p, u0, v0), (h, u0, v0), (h, u1, v0), (h, u1, v1), (2*p, u1, v1)]
    return sum((segment(a, b) for a, b in zip(pts, pts[1:])), [])


def common(n, a, b):
    # Expected number of shared positive edges of two independent connectors.
    cost = Q(1)
    p = 1
    while p < n:
        f = Counter()
        for u, v, h in product(range(a), range(b), range(p, 2*p)):
            f.update(stage(n, u, v, p, h))
        t = Q(sum(v*v for v in f.values()), (a*b*p)**2)
        check(t <= Q(12, p), 'expected stage overlap')
        cost += t
        p *= 2
    return cost


def paths():
    for n in (2, 4, 8, 16, 32):
        small = common(n, n, n)
        large = common(n, n//2, n)
        check(large < 25 and small < 25, 'full connector overlap')
        # A fixed dogleg in the first transverse direction shares an
        # initial segment of expected length proportional to n.
        dogleg = Q(sum((n-1-k)**2 for k in range(n)), n*n)
        check(dogleg >= Q(n, 10) if n >= 4 else dogleg > 0, 'dogleg counterexample')
        print('width, overlap equal/unequal, fixed-axis initial overlap', n, float(small), float(large), float(dogleg))
    for n in (2, 4, 8):
        for u, v in product(range(n), repeat=2):
            pp = [2**j for j in range(n.bit_length()-1)]
            for hs in product(*(range(p, 2*p) for p in pp)):
                path = [((0, 0, 0), 0)]+sum((stage(n, u, v, p, h) for p, h in zip(pp, hs)), [])
                check(len(path) == len(set(path)) == n+u+v, 'self avoidance')
                curr = (0, 0, 0)
                for x, j in path:
                    check(x == curr, 'path concatenation')
                    curr = tuple(p+int(i == j) for i, p in enumerate(x))
                check(curr == (n, u, v), 'endpoint')
    print('all small connector paths concatenate')


def telescope():
    for power in range(4, 35):
        l = 2**power+3
        n = 1
        cost = 0.
        while 2*n <= sqrt(l):
            # Switch one axis at a time through a third transverse axis.
            chain = [((1, n), (2, n)), ((2, n), (3, 2*n)),
                     ((3, 2*n), (1, 2*n)), ((1, 2*n), (2, 2*n))]
            for A, B in zip(chain, chain[1:]):
                check(len(set(A)&set(B)) == 1 and len({i for i, _ in A+B}) == 3, 'bridge')
                cost += n+sqrt(n+l/n)
            n *= 2
        check(cost < 20*sqrt(l), 'dyadic telescope')
        check(n <= l//4 and l/(n*n) <= 4, 'terminal width')
    print('three-axis switching and geometric telescope passed')


def fisher_intersection():
    # A rank-three tangent space meets any orthogonal image of another
    # rank-three tangent space in at least two dimensions in R^4.
    import numpy as np
    rng = np.random.default_rng(630)
    for _ in range(250):
        u, v = rng.normal(size=(2, 4))
        u, v = u/np.linalg.norm(u), v/np.linalg.norm(v)
        a, b = np.eye(4)-np.outer(u, u), np.eye(4)-np.outer(v, v)
        o, _ = np.linalg.qr(rng.normal(size=(4, 4)))
        ans = np.linalg.norm(a@o@b)**2
        check(2-1.e-11 <= ans <= 3+1.e-11, 'cap variance')
    # A single adjoint curvature always has one invariant direction.
    # Two co-linear ones cannot replace the two nonparallel readings.
    for k in (0., .01, .5, 1.):
        u = np.array([1., 0., 0.])
        v = np.array([sqrt(1-k*k), k, 0.])
        eig = np.linalg.eigvalsh(2*np.eye(3)-np.outer(u, u)-np.outer(v, v))
        check(abs(eig[0]-(1-sqrt(1-k*k))) < 1.e-12, 'collinearity test')
    print('two-link variation and collinear-color foil passed')


def straight_lower():
    from scipy.special import ive
    vals = []
    for beta in [1., 8., 32., 128., 512., 2048., 8192.]:
        rho = ive(2, 6*beta)/ive(1, 6*beta)
        z = beta*(1-rho)
        vals.append(float(z))
        check(.2 < z < .26, 'one-link attenuation')
    print('beta times worst one-link loss', vals)


if __name__ == '__main__':
    paths()
    telescope()
    fisher_intersection()
    straight_lower()
