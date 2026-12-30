"""Finite checks for the growing-depth action sandwich and its entropy balance."""

from itertools import product
from math import exp, log
import numpy as np
from scipy.integrate import quad

from stencil import D, E, ONE, check, adj, average, fresh, energy, expq, gauge, norm, noise_cost, qmul, section, unit


def tree_gauge(u):
    # No changes at block roots. The root-to-vertex path is in increasing
    # coordinate order within each block.
    g = np.broadcast_to(ONE, u.shape[:4]+(4,)).copy()
    for z in product((0, 1), repeat=4):
        if not any(z):
            continue
        mu = max(j for j in D if z[j])
        x = tuple(slice(i, None, 2) for i in z)
        y = tuple(slice(i, None, 2) for i in z-E[mu])
        g[x] = qmul(g[y], u[y+(mu,)])
    return gauge(u, g), g


def verify_trees(u):
    for z in product((0, 1), repeat=4):
        if not any(z):
            continue
        mu = max(j for j in D if z[j])
        y = tuple(slice(i, None, 2) for i in z-E[mu])
        check(np.max(abs(u[y+(mu,)]-ONE)) < 1.e-12, 'fixed internal tree')


def joint(u, v, w):
    return energy(u)+8*noise_cost(average(u), v)+6.7*noise_cost(average(v), w)


def nonlinear():
    rng = np.random.default_rng(255116)
    u, v, w = (expq(.13*rng.normal(size=(L,)*4+(4, 3))) for L in (8, 4, 2))
    before = joint(u, v, w)
    a, _ = tree_gauge(u)
    b, g = tree_gauge(v)
    for i in D:
        g = np.repeat(g, 2, axis=i)
    a = gauge(a, g)
    verify_trees(a)
    verify_trees(b)
    after = joint(a, b, w)
    check(abs(after-before) < 1.e-9, 'recursive gauge action')
    print('recursive two-level action error', abs(after-before))
    # Pure terminal gauge: the repeated section has zero energy. A non-flat
    # repeated section on the other hand has bare action 4^K times larger.
    to = unit(rng.normal(size=(2,)*4+(4,)))
    flat = gauge(fresh(2), to)
    check(abs(joint(section(section(flat)), section(flat), flat)) < 1.e-18, 'flat lift')
    ratios = [energy(section(w))/energy(w), energy(section(section(w)))/energy(w)]
    check(np.max(abs(np.array(ratios)-[4, 16])) < 1.e-10, 'simple lift growth')
    print('simple lift bare ratios, not a uniform trial', ratios)
    for k in range(1, 36):
        m = 2**k
        free = 3*sum(49*16**j for j in range(k))
        check(free*15 == 147*(m**4-1), 'free variable dimension')


def log_locality():
    # An arbitrary flat line holonomy on a one-dimensional test ring. Local
    # logarithm polynomials agree exactly below their winding length.
    n, loc, theta = 72, 21, .792
    def lap(t):
        X = np.eye(n, k=1, dtype=complex)
        X[-1, 0] = np.exp(1j*t)
        return 2.125*np.eye(n)-X-X.conj().T
    def loclog(A, d):
        x = np.eye(len(A), dtype=complex)
        y = log(5)*x
        C = x-A/5
        for k in range(1, d+1):
            x = C@x
            y = y-x/k
        return np.real(np.diag(y))
    H = lap(0)
    R = lap(theta)
    keep = np.arange(n-2)
    ref, twist, cut = loclog(H, loc), loclog(R, loc), loclog(R[np.ix_(keep, keep)], loc)
    check(np.max(abs(ref-twist)) < 1.e-12, 'flat holonomy and unwound polynomials')
    check(np.max(abs(cut[loc:-loc]-ref[0])) < 1.e-12 and abs(cut[0]-ref[0]) > .01,
          'Dirichlet compression changes only the boundary collar')
    # Gaussian domination with a constrained minimizer. Dropping the
    # constraint before extracting the energy can lose a positive cost.
    b = 3.
    val = quad(lambda x: exp(-b*(x-2)**2), -1, 1)[0]
    bound = exp(-b)*np.sqrt(np.pi/b)
    check(val < bound and val > 0 and bound < np.sqrt(np.pi/b)/10, 'constrained Gaussian')
    print('log boundary effect and constrained integral vs bound', cut[0]-ref[0], val, bound)


def compress():
    # y -> y / sqrt(1+|y|^2/t^2) in R^3.
    rng = np.random.default_rng(19182)
    for _ in range(150):
        scale = rng.uniform(-4, 4)
        y = rng.normal(size=3)*np.exp(scale)
        t = np.exp(rng.uniform(-1, 1))
        r = y@y/t**2
        x = y/np.sqrt(1+r)
        jac = (np.eye(3)-np.outer(y, y)/(t*t+y@y))/np.sqrt(1+r)
        check(x@x < t*t and np.linalg.norm(x-y) <= np.linalg.norm(y)*r,
              'compression length')
        check(abs(np.linalg.slogdet(jac)[1]+2.5*np.log1p(r)) < 1.e-8,
              'radial Jacobian')
    # A volume-uniform probability of remaining inside the chart must not be
    # used in an extensive lower bound.
    check((1-1.e-5)**1000000 < .0001, 'independent chart exits')
    print('radial compression and many-site exit tests passed')


def powers():
    # m^6 localization, m^-16 collar, c m^-5 Hessian. Compare losses per
    # bad cell to the extracted m^-37 B at B=m^80, in integer powers.
    for k in (1, 2, 3, 8, 24, 192):
        m = 2**k
        B = m**80
        heat = B//m**37
        check(heat > m**28 and m**46 < B and m**13*m**64 < B,
              'leading cell and compression exponents')
        check(k*k <= 2*m and m**(5+6+4) <= m**16, 'paths and determinant rates')
        # Upper end for the rough-site integral using Lipschitz continuity.
        check(m**(8+5+2*32) < B, 'rough term fluctuation vs threshold')
    print('polynomial exponent checks passed')


if __name__ == '__main__':
    powers()
    compress()
    log_locality()
    nonlinear()
