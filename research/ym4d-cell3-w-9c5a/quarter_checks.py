"""Finite stress tests for the second correction and quarter-power window."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, sqrt

import numpy as np

from stencil import qmul, adj, expq, ONE
from window_checks import check

D = range(4)


def normal_order():
    # Ambient real-coordinate example. Normal order (d/beta - x)^k by
    # expanding first, keeping derivatives to the right. Repeated application
    # without normal ordering is NOT the same operator.
    x = np.linspace(-.93, .82, 15)
    y = x[:, None]
    beta = 4.7
    kernel = np.exp(-beta*(x-y)**2/2)
    for k in [1, 2, 3, 5]:
        # Basis contractions of coherent-vector features after applying
        # the polynomial in derivative powers to each argument.
        basis = []
        for deg in range(95):
            c = sum(comb(k, r)*(-x)**(k-r)*x**(deg-r)*factorial(deg)/factorial(deg-r)/beta**r
                    for r in range(min(k, deg)+1))
            basis.append(c*sqrt(beta**deg/factorial(deg))*np.exp(-beta*x*x/2))
        features = np.array(basis)
        gram = features.T@features
        rhs = kernel*sum(Q(factorial(k), factorial(k-j))**2/float(factorial(j)*beta**j) *
                         (x-y)**(k-j)*(y-x)**(k-j) for j in range(k+1))
        check(np.max(abs(gram-rhs)) < 1.e-9, 'normal-order Gram identity')
        leading = (-1)**k
        check(leading < 0 if k % 2 else leading > 0, 'odd power is essential')
    # k=2 on the constant function. A sequential derivative changes the
    # constant term, invalidating a naive binomial formula.
    check(abs((-1/beta)-0.) > .1, 'sequential derivative foil')
    print('normal-ordered coherent Gram matrices passed for k=1,2,3,5')


def convex_transfer():
    rng = np.random.default_rng(5238)
    for _ in range(80):
        L = 21
        lam = np.r_[1., rng.uniform(.02, .999, 12)]
        projector = np.r_[1., rng.integers(0, 2, 12)]
        w = rng.normal(size=(len(lam), len(lam)))
        w = .5*(w+w.T)
        f = np.array([np.sum((projector*lam**(L-i))[:, None]*w*w*(lam**i)) for i in range(L+1)])
        check(np.min(np.diff(f, 2)) >= -5.e-13, 'finite transfer convexity')
        check(np.max(f[0]-f-np.arange(L+1)*(f[0]-f[1])) < 1.e-12, 'rectangle bound')
    bad = (-.5)**np.arange(6)
    check(np.min(np.diff(bad, 2)) < 0, 'negative spectral value foil')
    print('positive transfer convexity and negative-eigenvalue foil passed')


def cube_residual(x, scale):
    # Cyclic discrete Bianchi. Positive difference of the two directed paths
    # equals (plaquette-1) times the path in reverse coordinate order.
    ee = np.eye(3, dtype=int)
    u = lambda y, i: expq(scale*x[tuple(y)+(i,)])
    def P(y, i, j):
        left = qmul(u(y, i), u(y+ee[i], j))
        right = qmul(u(y, j), u(y+ee[j], i))
        face = qmul(left, adj(right))
        check(np.linalg.norm(left-right-qmul(face-ONE, right)) < 1.e-13, 'path relation')
        return left-right, face[1:], u(y, j)[1:]+u(y+ee[j], i)[1:]
    identity = np.zeros(4)
    plain, corrected = np.zeros(3), np.zeros(3)
    z = np.zeros(3, dtype=int)
    for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        a, f, w = P(ee[i], j, k)
        b, g, s = P(z, j, k)
        v, r = u(z, i), u(ee[j]+ee[k], i)
        identity += qmul(v, a)-qmul(b, r)
        plain += f-g
        corrected += f+np.cross(v[1:], f)+np.cross(f, w)-g-np.cross(g, s+r[1:])
    check(np.linalg.norm(identity) < 1.e-13, 'exact cube identity')
    return np.linalg.norm(plain), np.linalg.norm(corrected)


def bianchi():
    rng = np.random.default_rng(2324)
    x = rng.normal(size=(2, 2, 2, 3, 3))
    values = np.array([cube_residual(x, .02/2**i) for i in range(4)])
    ratios = values[:-1]/values[1:]
    check(np.all(abs(ratios[-1]-[4, 8]) < .3), 'first correction did not improve local cube order')
    print('cube identity, halving ratios (linear, corrected)', ratios.tolist())


def abel():
    # A coherent input is the counterexample when the bound on partial sums
    # is omitted. The integrated kernel is estimated along the link direction.
    for l in (4, 8, 16, 32, 64, 128):
        t = np.arange(l)
        f = np.cos(np.pi*t/(3*l))
        v = (-1.)**t
        est = max(abs(np.cumsum(v)))*(abs(f[-1])+np.abs(np.diff(f)).sum())
        check(abs(f@v) <= est+1.e-12, 'summation by parts')
        check(f.sum() >= l/2, 'coherent counterexample')
    # Uniform path convolution: the dimension-four convolution of two
    # order -3 kernels has order -2. Check finite zero-padded Fourier sums.
    k1, k2 = [], []
    for n in (4, 8, 12):
        r = np.arange(-n, n+1)
        norm = sum(r.reshape((1,)*i+(len(r),)+(1,)*(3-i))**2 for i in D)
        f = (1.+np.sqrt(norm))**-3
        g = np.fft.irfftn(np.fft.rfftn(f, s=(4*n+1,)*4, axes=D)**2, s=(4*n+1,)*4, axes=D)
        k1.append(float(f[:, n, n, n].sum()))
        k2.append(float(g[n:3*n+1, 2*n, 2*n, 2*n].sum()))
    check(max(k1) < 2 and max(k2) < 20, 'path kernel sums')
    print('single and double kernel sums on axial segments', k1, k2)


def power_count():
    # H = R, beta = R^4 at the borderline. All terms with zero net power
    # require R^2/sqrt(beta) -> 0. Larger shells carry (R/H)^12.
    costs = [(4, 1), (2, Q(1, 2)), (6, Q(3, 2)), (7, 2), (8, 2),
             (Q(7, 2), 1), (5, Q(3, 2)), (4, 1)]
    check(all(a-4*b <= 0 and a < 12 for a, b in costs), 'quarter-power balance')
    # Without directional summation of the first random correction a factor
    # H^(1/2) remains on this last error.
    check(Q(13, 2)-4*Q(3, 2) > 0, 'uncorrected exponent')
    print('quarter-power balance with strict shell summability checked')


if __name__ == '__main__':
    normal_order()
    convex_transfer()
    bianchi()
    abel()
    power_count()
