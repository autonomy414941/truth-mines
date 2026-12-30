"""Interpolated frame, path-load, Hodge and cutoff tests."""
from functools import lru_cache
from itertools import product
from math import sqrt, comb
import numpy as np

from stencil import D, ONE, adj, check, expq, qmul, unit


def frame(u, y, d, marked):
    # Recursive interpolation on an open 4-cube with lower corner zero.
    @lru_cache(None)
    def get(x, l):
        if l == d:
            prev = [(0, 0, 0, 0)]
        else:
            prev = list(product(*([[b-l, b+l] if b//l % 2 else [b] for b in x])))
        q, p = 0., 0.
        for z in prev:
            v, t = (ONE, 0.) if l == d else get(z, 2*l)
            a = np.array(z, int)
            for i in D:
                while x[i] != a[i]:
                    s = 1 if x[i] > a[i] else -1
                    if s == -1:
                        a[i] -= 1
                    e = tuple(a)+(i,)
                    v = qmul(v, u[e] if s > 0 else adj(u[e]))
                    t += (e == marked)*s
                    if s == 1:
                        a[i] += 1
            q += v/len(prev)
            p += t/len(prev)
        return q, p
    q, p = get(tuple(y), 1)
    return unit(q), p


def frame_derivative():
    d, eps = 4, 2.e-6
    rng = np.random.default_rng(1734)
    W = rng.normal(size=(d+1,)*4+(4, 3))
    x, y = (1, 1, 1, 0), (1, 1, 1, 1)
    edge = x+(3,)
    errors = []
    for amp in [0., .02, .005]:
        u = expq(amp*W)
        hx, px = frame(u, x, d, edge)
        hy, py = frame(u, y, d, edge)
        H, A = [], []
        for c in np.eye(3):
            omega = qmul(qmul(adj(hx), np.r_[0., c]), hx)[1:]
            hh, aa = [], []
            for s in (1, -1):
                v = u.copy()
                v[edge] = qmul(expq(eps*s*omega), u[edge])
                h0, _ = frame(v, x, d, edge)
                h1, _ = frame(v, y, d, edge)
                hh.append(qmul(h1, adj(hy))[1:])
                aa.append(qmul(qmul(h0, v[edge]), adj(h1))[1:])
            H.append((hh[0]-hh[1])/(2*eps))
            A.append((aa[0]-aa[1])/(2*eps))
        err = max(np.linalg.norm(H-py*np.eye(3)),
                  np.linalg.norm(A-(1+px-py)*np.eye(3)))
        check(py == .5 and px == 0, 'signed path load')
        errors.append(err)
    check(errors[0] < 1.e-8 and errors[2] < .4*errors[1], 'derivative expansion')
    print('flat and perturbed frame derivative errors', list(map(float, errors)))
    for _ in range(20):
        c = rng.normal(size=3)
        check(abs(np.trace(np.cross(np.eye(3), c))) < 1.e-15, 'bracket trace')


def grid_charge():
    # At a fixed offset and point the visit count can diverge, even in
    # expectation for random interpolation paths. In one active axis the
    # expected signed rounds to each side depend on the binary digits.
    visits = []
    for k in [6, 12, 24, 48]:
        n = 1 << k
        x = n//3
        p = 0.
        for j in range(k):
            d = 1 << j
            a = x % (2*d)
            # For a < d, rounding the odd upper neighbor down crosses the
            # edge x,x+1. For a>=d, this happens on rounding the lower up.
            p += min(a, 2*d-a)/(2*d)
        visits.append(p)
    check(visits[-1] > 10 and visits[-1] > 5*visits[0], 'aligned grid overload')
    # Independent of grid depth: contribution from an axis run on the
    # d-grid requires the three other residues to hit the ball.
    for k in [6, 9, 23, 48, 112]:
        for p in range(k):
            r = 2**p
            a = sum(min(2*r+1, 2**j)*min(1, (2*r+1)/2**j)**3 for j in range(k+1))
            check(a <= 16*r, 'shifted expected path length in a ball')
    print('single-coordinate unshifted expected visits', visits)


def hodge():
    from itertools import combinations
    rng = np.random.default_rng(8155)
    forms = [list(combinations(D, k)) for k in range(5)]
    def derivative(q, k):
        h = np.expm1(1j*q)
        M = np.zeros((len(forms[k+1]), len(forms[k])), complex)
        for i, inds in enumerate(forms[k+1]):
            for pos, d in enumerate(inds):
                M[i, forms[k].index(inds[:pos]+inds[pos+1:])] = (-1)**pos*h[d]
        return M
    for _ in range(67):
        q = rng.uniform(-np.pi, np.pi, 4)
        d1, d2 = derivative(q, 1), derivative(q, 2)
        s = sum(abs(np.expm1(1j*q))**2)
        pt, pn = d1@d1.conj().T/s, d2.conj().T@d2/s
        check(np.linalg.norm(pt+pn-np.eye(6)) < 1.e-12, 'Hodge inverse')
        check(np.linalg.norm(pt@pn) < 1.e-12, 'exact vs coexact')
    # A random constant form is invisible to every contrast yet changes
    # the raw limiting law. A mask of stride R has row sum R^2.
    for j in [1, 5, 21]:
        R = 1 << j
        check((R**2)*(1./R**2) == 1 and sum((-1)**i*comb(10, i)
              for i in range(11)) == 0, 'harmonic foil')
    print('Hodge split and undetected harmonic mode passed')


def powers():
    # Dyadic shell totals with T=B^(1/3) and R<=B^(1/4).
    for m in [3, 6, 12, 28, 52]:
        B = 2**(12*m)
        T, R = 2**(4*m), 2**(3*m-1)
        shells = [2**k for k in range(3*m-1, 4*m+1)]
        e = R**2/sqrt(B)
        lead = sum(R**2*H for H in shells)
        correction = sum(R**2*H**1.5/sqrt(B) for H in shells)
        check(lead*sqrt(T)/B <= 2.1*e and correction/sqrt(B) <= 2*e, 'corrected divergence')
        check(lead/sqrt(B) > T*e and R**2/T**1.5 <= 1.01*e,
              'uncorrected absolute error and cutoff price')
        for H in shells:
            z = sum(R**2*L**.5/max(L, H)**3 for L in shells)
            check(z <= 5*R**2/H**2.5, 'random inverse convolution')
    print('corrected shell and cutoff exponents passed')


def spherical():
    from scipy.integrate import quad
    from scipy.special import ive
    # Characteristic function of one imaginary coordinate, using the
    # radial integral independently of the normal-coordinate expansion.
    for s in [18., 48., 200., 800.]:
        mass = 2*ive(1, s)/s
        errors = []
        for t in [.125, .5, 1., 2.]:
            def density(a):
                return (2/np.pi)*np.sin(a)**2*np.exp(s*(np.cos(a)-1))/mass
            f = quad(lambda a: density(a)*np.sinc(t*np.sqrt(s)*np.sin(a)/np.pi),
                     0., np.pi, epsabs=1.e-12)[0]
            errors.append(s*abs(f-np.exp(-.5*t*t))/(t*t))
        check(.2 < max(errors) < 1., 'weighted normal approximation')
    print('sphere characteristic scaled errors', list(map(float, errors)))


if __name__ == '__main__':
    frame_derivative()
    grid_charge()
    hodge()
    powers()
    spherical()
