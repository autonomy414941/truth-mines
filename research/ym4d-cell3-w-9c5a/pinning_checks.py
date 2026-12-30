"""Checks for a one-link penultimate residual response in a time-zero test."""
from math import pi, sqrt, exp, cos
import numpy as np
from scipy.integrate import quad
from stencil import average, check, expq, unit
from spatial_checks import center, square


def hat(x):
    return np.maximum(1.-abs(x), 0.)


def response(n):
    p = (5*n*n+1)/(6*n*n)
    return p**3/4.


def mask():
    for n in [1, 2, 3, 4, 8, 16, 64, 1024]:
        x = np.arange(1-n, n)
        a = (n-abs(x))/n**2
        u = np.full(n, 1./n)
        b = np.convolve(a, u)
        y = np.arange(1-n, 2*n-1)
        r = 2*n
        px = np.dot(b, r*(hat((y+1)/r-1)-hat(y/r-1)))
        py = np.dot(b, (y >= 0) & (y < r))
        pz = np.dot(a, hat(x/r))
        check(abs(px-py)+abs(py-pz) < 1.e-12, 'three identical factors')
        check(abs(px*py*pz/4-response(n)) < 1.e-12, 'face response')
        check(125/864 <= response(n) <= .25, 'uniform positive derivative')
    print('exact spatial response formula passed')


def spatial_vector(M):
    x = np.arange(-2*M, 2*M)
    w = np.zeros((4*M,)*3+(3, 3))
    w[..., 1, 2] = (hat(x[:, None, None]/M-1)*((x >= M) & (x < 2*M))[None, :, None]
                    *hat(x[None, None, :]/M)/M)
    return w


def coarse_face(u, n):
    while n > 1:
        u = center(u)
        n //= 2
    return square(u)[4, 6, 4, 1:]


def cubic(w):
    return np.cbrt((np.linalg.norm(w, axis=-1)**3).sum())


def nonlinear():
    rng = np.random.default_rng(811)
    for n in [1, 2, 4]:
        M = 2*n
        v = spatial_vector(M)
        flat = np.array([0., 0., response(n)])
        b = rng.normal(size=v.shape)
        b /= cubic(b)
        errs = []
        for a in [0., .1, .03, .01, .003]:
            # Ambient perturbation need not itself be a link.
            r = rng.normal(size=v.shape[:-1]+(4,))
            r /= cubic(r)
            xi = a*r
            step = 1.e-5
            u, w = [coarse_face(unit(expq(a*b+e*step*v)+xi), n) for e in [1, -1]]
            diff = np.linalg.norm((u-w)/(2*step)-flat)
            check(diff < 1.1*a+1.e-9, 'nonlinear angular response')
            errs.append(diff)
        check(abs(cubic(v)) <= 1.01, 'spatial l3 interpolation')
        print('n, response, finite-difference errors', n, response(n), np.round(errs, 8))
    # A perturbation supported on a non-observed time layer cannot
    # give an automatic transverse response by dimension counting.
    v = spatial_vector(2)*hat(np.array([2.]))[0]
    check(cubic(v) == 0., 'time-layer foil')


def inner(terms):
    # Squared l2 norm of a fixed signed combination of tensor products.
    return sum(a*b*np.prod([np.dot(u,v) for u,v in zip(x,y)])
               for a,x in terms for b,y in terms)


def rank_one(R, smooth=True):
    x = np.arange(-2*R, 2*R)
    f = hat(x/R) if smooth else ((0 <= x) & (x < R)).astype(float)
    g = ((x >= 0) & (x < R)).astype(float)
    return [f, g/R, f, f]


def flat_energy(R, test=False):
    # Fast exact contraction of the 4D derivative of the mean on
    # prolongations. Only component 1 is present. H is the expected
    # starting connector. The integral over its order position contains
    # a polynomial of degree three, so two Gauss points suffice.
    w = rank_one(R)
    avg = lambda u: .25*(np.roll(u, 1)+2*u+np.roll(u, -1))
    a = [u[::2] for u in w]
    s = [avg(u)[::2] for u in w]
    b = [u.copy() for u in a]
    b[1] = (w[1]+np.roll(w[1], -1))[::2]
    s[1] = avg(w[1]+np.roll(w[1], -1))[::2]
    H = []
    for t in [.5-.5/sqrt(3), .5+.5/sqrt(3)]:
        f = [(1-t)*u+t*z for u,z in zip(a,s)]
        f[1] = .25*(w[1]-np.roll(w[1],1))[::2]
        H.append((.5,f))
    def shift(f,i):
        return [np.roll(u,-1) if j == i else u for j,u in enumerate(f)]
    val = 0.
    for i in range(4):
        terms = H+[(-c,shift(f,i)) for c,f in H]
        if i == 1:
            terms.extend([(1.,s),(-1.,b)])
        val += inner(terms)
    if test:
        X = np.zeros((4*R,)*4+(4,3))
        X[...,1,0] = np.einsum('i,j,k,l->ijkl', *w)
        eps = 1.e-5
        out = [(unit(average(expq(t*eps*X)))[...,1:]) for t in [1.,-1.]]
        L = (out[0]-out[1])/(2*eps)
        L[...,1,0] -= np.einsum('i,j,k,l->ijkl', *b)
        check(abs((L*L).sum()-val) < 1.e-9, 'exact 4D derivative versus tensor')
    return val


def curl(R, smooth):
    w = rank_one(R, smooth)
    return sum(np.prod([np.dot(u,u) if j != i else np.dot(u-np.roll(u,1),u-np.roll(u,1))
                        for j,u in enumerate(w)]) for i in [0,2,3])


def prolong():
    total = 0.
    for k in range(1, 15):
        R = 2**k
        v = flat_energy(R, k == 1)
        total += v
        c = curl(R, True)
        bad = curl(R, False)
        check(-1.e-10 <= v <= 12./R, 'ridge loss')
        check(c <= 6. and abs(bad-6*R) < 1.e-9, 'transverse continuity is needed')
        if k in [1, 4, 8, 14]:
            print('R, influence, sum, smooth and jump curls',
                  R, round(v,9), round(total,6), round(c,6), bad)



def half_ball():
    rng = np.random.default_rng(933)
    # Direction selected according to the unknown first derivative
    # of the conditional action. Both target signs fit on that same side.
    for r in [0., pi, 2*pi, 4*pi, 80*pi, 1.e6]:
        for _ in range(200):
            b = rng.normal(size=3)
            b /= np.linalg.norm(b)
            y = rng.normal(size=3)
            y *= r/np.linalg.norm(y)
            if _ == 0:
                y = r*b
            z = y-4*pi*b
            t = np.linalg.norm(z)
            d = z/t if t else b
            for phase in [0., pi]:
                f = (phase-t)%(2*pi)
                u = -4*pi*b+f*d
                check(u@b <= -2*pi+1.e-10 and np.linalg.norm(u) <= 6*pi+1.e-10,
                      'half-ball interior')
                check(abs(cos(np.linalg.norm(y+u))-cos(phase)) < 1.e-10,
                      'both signs even at large radial phase')
    # Without the favorable half-space an arbitrarily large linear
    # score precludes a uniform pointwise likelihood lower bound.
    b = np.array([1., 0., 0.])
    def S(u):
        return 1.e6*b@u+u@u
    check(S(b) > 1.e5 and S(-b) < 1., 'uncontrolled linear term')
    print('both phases on the descent half-ball and linear-score foil passed')

def critical():
    # Radial resonance foil in the conditional variance argument.
    for t in [0., pi, 13*pi, 800*pi]:
        # Constant radius would give no lower bound from a single
        # unweighted mean derivative. Unit translations in all colors
        # instead control the divergence.
        s = np.sin(t)
        div = np.cos(2*t)+(np.sin(2*t)/t if t else 2.)
        check(abs(s) < 1.e-10 and div > .99, 'resonant radius')
    for r0 in [0., pi, 10*pi, 100*pi]:
        f = lambda x: np.exp(-x*x/2)/sqrt(2*pi)
        # A single radial shift already gives a uniform positive variance
        # at the exact resonances.
        m = quad(lambda x: f(x)*cos(x+r0), -12, 12)[0]
        v = quad(lambda x: f(x)*cos(x+r0)**2, -12, 12)[0]-m*m
        check(v > .19, 'cosine variance near a resonance')
    # Check the localized score identity. Leaving out the cutoff
    # derivative would be invalid even for a one-dimensional Gaussian.
    g = lambda x: exp(-x*x/2)/sqrt(2*pi)
    chi = lambda x: exp(-.5*x*x)
    a = quad(lambda x: g(x)*(x*chi(x))**2, -12, 12)[0]
    b = quad(lambda x: g(x)*chi(x)**2, -12, 12)[0]
    check(abs(a-(b-2*a)) < 1.e-12 and abs(a-b) > .2, 'cutoff score terms')
    print('radial resonances, cosine variance and cutoff score passed')


if __name__ == '__main__':
    mask()
    nonlinear()
    prolong()
    critical()
    half_ball()
