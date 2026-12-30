"""Independent tests of centered shell coercivity and the nonlinear expansion."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, pi
import numpy as np
from scipy.special import roots_hermitenorm, ive

from stencil import D, OFFSETS, E, expq, average, energy, noise_cost, fresh, check

CORNERS = list(product((0, 1), repeat=4))
INDEX = {(x, j): 4*k+j for k, x in enumerate(CORNERS) for j in D}
TREE = [INDEX[tuple(np.array(x)-E[max(np.flatnonzero(x))]), max(np.flatnonzero(x))]
        for x in CORNERS[1:]]
FREE = [i for i in range(64) if i not in TREE]


def linear(q):
    # One-color Bloch symbol, directly on the sixteen site cell.
    def edge(x, j):
        y = np.asarray(x)
        a = np.zeros(64, complex)
        a[INDEX[tuple(y % 2), j]] = np.exp(1j*np.dot(q, y//2))
        return a
    curl = np.array([edge(x, i)+edge(x+E[i], j)-edge(x+E[j], i)-edge(x, j)
                     for x in CORNERS for i, j in combinations(D, 2)])
    conn = {}
    C = np.zeros((4, 64), complex)
    for z in OFFSETS:
        n = sum(map(abs, z))
        conn[z] = np.zeros(64, complex)
        for j in D:
            if z[j] != 0:
                p = tuple(z-z[j]*E[j])
                conn[z] += (conn[p]+z[j]*edge(p if z[j] > 0 else z, j))/n
        for j in D:
            C[j] += ((1-np.exp(1j*q[j]))*conn[z]+edge(z, j)+edge(z+E[j], j))/(16*2**n)
    return curl, C


def shell_checks():
    rng = np.random.default_rng(577111)
    check(len(FREE) == 49 and len(set(TREE)) == 15, 'tree count')
    samples = [pi*np.array(v) for v in CORNERS]
    samples.extend(rng.uniform(-pi, pi, (20, 4)))
    extrema = {k: [1.e4, 0.] for k in (1., 16/3, 8., 50.)}
    for q in samples:
        curl, C = linear(q)
        for gamma, vals in extrema.items():
            H = curl.conj().T@curl+gamma*C.conj().T@C
            s = np.linalg.eigvalsh(H)
            v = np.linalg.eigvalsh(H[np.ix_(FREE, FREE)])
            check(max(abs(s[:15])) < 1.e-11 and s[15] > .1, 'fifteen tree gauges')
            check(v[0] > .001 and v[-1] < 500, 'sampled tree coercivity')
            vals[0], vals[1] = min(vals[0], v[0]), max(vals[1], v[-1])
    print('49-link Bloch sampled eigenvalue intervals',
          {round(a, 4): np.round(v, 6).tolist() for a, v in extrema.items()})
    # Nonlinear test in an independent real phase pi wave and random colors.
    q = pi*np.array([1, 0, 1, 1])
    curl, C = linear(q)
    w = rng.normal(size=(64, 3))
    w[TREE] = 0
    x = np.zeros((4,)*4+(4, 3))
    for z in product(range(4), repeat=4):
        r = np.array(z)
        for j in D:
            x[z+(j,)] = np.cos((r//2)@q)*w[INDEX[tuple(r % 2), j]]
    g = 8.
    exact = 16*(np.linalg.norm(curl@w)**2+g*np.linalg.norm(C@w)**2)
    residual = []
    for eps in [.01, .005, .0025]:
        out = 0.
        for sign in (1, -1):
            U = expq(eps*sign*x)
            out += energy(U)+g*noise_cost(average(U), fresh(2))
        residual.append(abs(out/(eps*eps*exact)-1))
    check(residual[-1] < 3.e-5 and residual[-1] < .08*residual[0], 'centered second variation')
    print('relative nonlinear second variation errors', list(map(float, residual)))


def partial_instability():
    # Quadratic background Q. Add a telescoping nonlinear fourth-order
    # coboundary to the local action densities. The total action is unchanged.
    # If densities are selected separately, a Gaussian integral diverges.
    # Average on 12 translates. Check every subfamily on a 16-cycle, exactly.
    n, d = 16, 12
    worst, smeared = Q(1, 2), Q(1, 2)
    for mask in range(1 << n):
        theta = [(mask >> i) & 1 for i in range(n)]
        delta = min(b-a for b, a in zip(theta[-1:]+theta[:-1], theta))
        shifted = min(theta[(i-d) % n]-theta[i] for i in range(n))
        worst = min(worst, Q(1, 2)+4*delta)
        smeared = min(smeared, Q(1, 2)+Q(4*shifted, d))
    check(worst == -Q(7, 2) and smeared == Q(1, 6), 'partial stability')
    print('minimum large-amplitude coefficients, single vs averaged', worst, smeared)


def cauchy_graph():
    # Evaluate a Gaussian expectation of three local exponentials. The
    # derivative expansion groups by connected components of the degree graph.
    t = np.array([.7, .2, -1.3])
    C = np.array([[1., .12, -.08], [.12, 1.1, .05], [-.08, .05, .95]])
    edges = list(combinations(range(3), 2))
    base = np.exp(-.5*t**2*np.diag(C))
    a = [-t[i]*t[j]*C[i, j] for i, j in edges]
    cumulant = base.prod()*(np.exp(sum(a))-sum(np.exp(a))+2)
    active = 0.
    for i, j, k in product(range(11), repeat=3):
        if sum(x > 0 for x in [i, j, k]) >= 2:
            active += np.prod([x**m/factorial(m) for x, m in zip(a, (i, j, k))])
    check(abs(active*base.prod()-cumulant) < 1.e-14, 'connected degree graph')
    # Precision after marginalization is a Schur complement, not the
    # restriction of the original precision.
    H = np.linalg.inv(C)
    keep = [0, 2]
    x = np.array([.25, -1.])
    v = np.array([x[0], -(H[1, keep]@x)/H[1, 1], x[1]])
    score = x@np.linalg.solve(C[np.ix_(keep, keep)], x)
    check(abs(v@H@v-score) < 1.e-14 and x@H[np.ix_(keep, keep)]@x-score > .0001,
          'compression minimization')
    rng = np.random.default_rng(12143)
    lam = np.linalg.eigvalsh(H)[0]
    for _ in range(60):
        Z = C.astype(complex)
        for i, j in edges:
            Z[i, j] = Z[j, i] = C[i, j]*1.25*np.exp(1j*rng.uniform(-pi, pi))
        check(np.linalg.eigvalsh(np.linalg.inv(Z).real).min() > lam/2, 'covariance polydisc')
    check(np.linalg.eigvalsh(np.array([[1., 1.01], [1.01, 1.]])).min() < 0,
          'an oversized polydisc can lose positivity')
    print('connected Gaussian graph test, real cumulant', cumulant)


def laplace():
    # A scalar stable cubic correction with a nonzero quartic stabilizer.
    # S(y)=y^2/2+y^3/4+y^4/8. Removing the stabilizer would invalidate
    # termwise exponentiation at large negative y.
    x, w = roots_hermitenorm(128)
    w /= sum(w)
    c = 15/32-3/8
    vals = []
    for B in (128., 256., 512., 1024., 2048., 4096.):
        # The integrated linear Taylor term in 1/sqrt(B) vanishes.
        A = (w@np.exp(-x**3/(4*np.sqrt(B))-x**4/(8*B)))
        vals.append(B*np.log(A))
    check(abs(vals[-1]-c) < .0004 and abs(vals[-1]-c) < .04*abs(vals[0]-c),
          'first connected correction rate')
    print('scaled Laplace remainders and formal coefficient', vals[0], vals[-1], c)
    # log z is smooth at m=0 even though |m| is not.
    t = np.array([.08, .04, .02, .01])
    s = np.log(2*ive(1, t)/t)+t
    check(abs(s[-1]/t[-1]**2-.125) < 1.e-6, 'Bessel at zero')
    der = (np.log(2*ive(1, 1.e-6)/1.e-6)+1.e-6)/1.e-6
    check(abs(der) < .001 and abs(der-1) > .9, 'split cusp foil')


if __name__ == '__main__':
    partial_instability()
    cauchy_graph()
    laplace()
    shell_checks()
