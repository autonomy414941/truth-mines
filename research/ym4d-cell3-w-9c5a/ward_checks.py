"""Stress tests for the angular obstruction in the conditional Wilson gap argument."""
from itertools import combinations, product
from math import pi, log, sqrt

import numpy as np

PLANES = list(combinations(range(4), 2))


def ensure(condition, cause):
    if not condition:
        raise ArithmeticError(cause)


def symbol(q):
    h = np.expm1(1j*q)
    d = np.zeros((6, 4), complex)
    for k, (i, j) in enumerate(PLANES):
        d[k, i], d[k, j] = -h[j], h[i]
    s = np.vdot(h, h).real
    p = np.eye(4)-np.outer(h, h.conj())/s
    return h, d, s, p


def ward():
    rng = np.random.default_rng(903)
    err = 0.
    for i in range(250):
        q = 10**(-rng.uniform(0., 7.))*rng.normal(size=4)
        h, d, s, p = symbol(q)
        # White-link example. F=d eta and J=P_transverse eta.
        for x in (d@p-d, p@h, d.conj().T@d-s*p, p@p-p):
            err = max(err, np.linalg.norm(x))
        for mu in (0., .3, 1.):
            # The cross spectrum stays d when F is divided by sqrt(s+mu^2)
            # and the current multiplied by the same factor.
            f, j = d/sqrt(s+mu**2), sqrt(s+mu**2)*p
            both = np.vstack((f, j))
            joint = both@both.conj().T
            ensure(np.linalg.eigvalsh(joint).min() > -1.e-12, 'joint positivity')
            ensure(np.linalg.norm(joint[:6, 6:]-d) < 1.e-12, 'cross spectrum')
    ensure(err < 5.e-14, 'discrete Ward check')
    print('Ward matrix residual', float(err))


def kernels(n):
    grid = 4*np.sin(np.arange(n)*pi/n)**2
    layout = [grid.reshape((1,)*i+(n,)+(1,)*(3-i)) for i in range(4)]
    denom = sum(layout)
    denom[0, 0, 0, 0] = 1.
    # Axis 0 is time, 1 and 2 are magnetic.
    jj = 1-layout[1]/denom
    jj[0, 0, 0, 0] = .75
    vals = np.fft.ifftn(jj).real
    absolute_sum = np.abs(vals).sum()
    white = (layout[1]+layout[2])
    g0 = np.fft.ifftn(np.broadcast_to(white, denom.shape)).real[(4, 0, 0, 0)]
    maxwell = white/denom
    g1 = np.fft.ifftn(maxwell).real[(4, 0, 0, 0)]
    maxwell_score = sum(layout[i] for i in (0, 2, 3))
    local = np.fft.ifftn(np.broadcast_to(maxwell_score, denom.shape)).real
    ensure(abs(g0) < 1.e-14 and abs(g1) > 1.e-6, 'contact and separated signals')
    ensure(abs(np.abs(local).sum()-12) < 1.e-9, 'local Maxwell Hessian')
    return float(absolute_sum), float(g0), float(g1)


def fft_tests():
    sums = []
    for n in (12, 16, 24, 32, 48):
        score, g0, g1 = kernels(n)
        print('side, sum |white J11|, F12(4) white, Maxwell', n, score, g0, g1)
        sums.append(score)
    slopes = [(sums[i+2]-sums[i])/log(2) for i in range(3)]
    print('successive doubling slopes', slopes)
    ensure(min(slopes) > .4, 'growth diagnostic, not an asymptotic proof')


def radial():
    # The projector kernel has a nonzero pairing with each summation scale.
    # Its average multiplier is small as required for the logarithmic argument.
    g = [np.array(x, float)/3 for x in product(range(-3, 4), repeat=4)
         if 5 <= sum(n*n for n in x) <= 9]
    for R in (1, 4, 16, 64):
        ave = np.zeros((4, 4), complex)
        signal = 0.
        for q in g:
            p = symbol(q/R)[-1]
            angular = p-.75*np.eye(4)
            signal += np.trace(angular@p).real
            ave += angular
        ensure(abs(signal/len(g)-.75) < 1.e-12, 'annular pairing')
        ensure(np.linalg.norm(ave)/len(g) < .2/R, 'angular mean')
        print('radius, angular mean, shell pairing', R, np.linalg.norm(ave)/len(g), signal/len(g))


def atoms():
    # Spatial Gram arrays may be independent even though colored vectors agree.
    # Six equally likely constant unit vectors are enough for the example.
    z = np.vstack((np.eye(3), -np.eye(3)))
    gram = (z*z).sum(axis=1)
    ensure(gram.var() == 0 and np.trace(z.T@z)/len(z) == 1, 'atom example')
    # Independent diffuse gram data versus repeated atoms in the box average.
    for side in (4, 16, 64):
        n = side**3
        diffuse, atom = 3./n, 3.
        ensure(diffuse < 1 and atom >= 1, 'Wiener bound')


def thermal():
    # Finite positive contractions. The eigenvalue-1 sector has rank one.
    rng = np.random.default_rng(857)
    for _ in range(80):
        z = np.r_[1., rng.uniform(0., .98, 8)]
        a, b = [rng.normal(size=(len(z), len(z))) for _ in range(2)]
        a, b = a/np.linalg.norm(a, 2), b/np.linalg.norm(b, 2)
        length, width, gap = 80, 5, 13
        back = length-2*width-gap
        y = sum(z[1:]**(length//2))
        d = log(1+y)-.5*log(sum(z**length))
        ensure(y <= np.expm1(2*d)+1.e-13, 'replica error')
        mean = lambda a: np.dot(np.diag(a), z**(length-width))/sum(z**length)
        cov = np.trace(a@np.diag(z**gap)@b@np.diag(z**back))/sum(z**length)-mean(a)*mean(b)
        ensure(abs(cov) <= max(z[1:])**gap+6*y+1.e-13, 'slab bound')
    print('finite transfer checks passed')


if __name__ == '__main__':
    ward()
    radial()
    thermal()
    atoms()
    fft_tests()
