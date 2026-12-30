"""Finite diagnostics for the conditional-product neutral heat bound."""
from fractions import Fraction as Q
from itertools import product
from math import exp, log
import numpy as np


def check(test, cause):
    if not test:
        raise ArithmeticError(cause)


def anti_concentration():
    # Arbitrarily spaced values, using a random frequency avoids resonance.
    f = np.array([-2., 0., 2., 50.])*np.pi
    p = np.array([.1, .4, .35, .15])
    d = f[:, None]-f[None, :]
    off = np.abs(d) > 1
    single = np.sum(p[:, None]*p[None, :]*(1-np.cos(d)))
    averaged = np.sum(p[:, None]*p[None, :]*(1-np.sinc(4*d/np.pi)))
    check(abs(single) < 1.e-12 and averaged >= .75*(p[:, None]*p[None, :])[off].sum(),
          'random frequency vs resonant frequency')
    print('resonant and randomized circular dispersion', float(single), float(averaged))


def product_cutoff():
    # Heterogeneous independent eigenvalue selections. The bound counts
    # non-leading factors, not dimensions of the original lattice space.
    m = 144
    p = Q(1, 4)
    law = [Q(1)]
    mu = Q(0)
    for j in range(m):
        rare = p*Q(2+(j % 3), 4)
        mu += rare
        z = [Q(0)]*(len(law)+1)
        for i, q in enumerate(law):
            z[i] += q*(1-rare)
            z[i+1] += q*rare
        law = z
    small = sum(q for i, q in enumerate(law) if 2*i < mu)
    check(sum(law) == 1 and float(small) < exp(-float(mu)/8), 'exact eigenvalue tail')
    print('product cutoff, exact lower tail vs exponential', float(small), exp(-float(mu)/8))
    # Without conditioning, all factors can look individually diverse even
    # though the joint feature matrix has rank only two.
    r = np.array([sqrtp(p), sqrtp(1-p)])
    s = np.array([sqrtp(p), -sqrtp(1-p)])
    x = np.array([1.])
    y = np.array([1.])
    for _ in range(6):
        x, y = np.kron(x, r), np.kron(y, s)
    mixed = .5*(np.outer(x, x)+np.outer(y, y))
    check(np.linalg.matrix_rank(mixed, tol=1.e-10) == 2, 'common label foil')


def sqrtp(p):
    return np.sqrt(float(p))


def matrix_test():
    # Finite reversible PSD Markov dynamics with positive stationary state.
    # Block moments deliberately do not commute with the transfer.
    rng = np.random.default_rng(38311)
    m, prob = 4, .225
    configs = np.array(list(product([0., 1.], repeat=m)))
    f = configs*2.3
    a = rng.normal(size=(len(f), 5))
    h = np.exp(-.18*np.sum((a[:, None]-a[None, :])**2, axis=2))
    h += 5*np.eye(len(f))
    stat = h.sum(axis=1)/h.sum()
    t = h/np.sqrt(np.outer(h.sum(axis=1), h.sum(axis=1)))
    check(np.linalg.eigvalsh(t).min() > 0, 'positive transfer')
    kernel = np.prod(1-prob+prob*np.cos(f[:, None, :]-f[None, :, :]), axis=2)
    vectors = []
    for row in f:
        v = np.array([1.])
        for phase in row:
            v = np.kron(v, [np.sqrt(1-prob), np.sqrt(prob)*np.cos(phase), np.sqrt(prob)*np.sin(phase)])
        vectors.append(v)
    features = np.array(vectors)
    check(np.max(abs(kernel-features@features.T)) < 1.e-13, 'real feature identity')
    weights = (1+np.sin(np.arange(len(f))))/2
    mass = stat@weights
    A = (np.sqrt(stat*weights/mass))[:, None]*features
    rho, small = A@A.T, A.T@A
    check(np.max(abs(np.linalg.eigvalsh(rho)-np.linalg.eigvalsh(small)[-len(f):])) < 1.e-12,
          'polar spectral transfer')
    check(abs(np.trace(rho)-1) < 1.e-12 and np.linalg.norm(t@rho-rho@t) > 1.e-4, 'noncommutation')
    kval = 2
    tk = np.linalg.matrix_power(t, kval)
    weighted_lower = np.sqrt(stat*weights)@tk@np.sqrt(stat*weights)
    check(weighted_lower >= mass**2-1.e-12, 'tilted mass')
    check(abs(np.trace(rho@tk)-np.sum((np.sqrt(np.outer(stat*weights, stat*weights))/mass) *
                                       tk*kernel)) < 1.e-12, 'kernel comparison')
    eig, vec = np.linalg.eigh(rho)
    keep = eig < .2
    good = (vec[:, keep]*eig[keep])@vec[:, keep].T
    check(np.trace(good@tk) > 0, 'positive retained weight')
    tv, te = np.linalg.eigh(t)
    for frac in [.1, .3, .5, .9, 1.1]:
        cut = frac*np.trace(good@tk)
        mask = tv**kval >= cut
        tr_on = np.trace(good@(te[:, mask]@te[:, mask].T))
        check(tr_on >= np.trace(good@tk)-cut-1.e-12, 'spectral retained weight')
        check(tr_on <= mask.sum()*np.linalg.eigvalsh(good)[-1]+1.e-12, 'rank cutoff')
    for k in [2, 4, 7, 12, 24]:
        lhs = np.trace(np.linalg.matrix_power(t, k))
        rhs = np.trace(good@tk)**(k/kval)/np.linalg.eigvalsh(good)[-1]
        check(lhs+1.e-12 >= rhs, 'Jensen under retained operator')
    print('noncommuting feature comparison and Jensen tests passed')


def parameters():
    # Abstract constants. Use a fraction of R for the first overlap. A fixed
    # single step could lose a factor R through the exterior conditioning.
    u, b, c, eps = .06, .015, .65, .03
    B = 3*log(2/c)/eps+2*b
    A = (B+1)/u
    for y in [1, 2, 11]:
        lp = A*y
        # Work directly with p*m, avoiding tiny exponentials.
        for pm in [20, 50, 1000]:
            check(u*pm*lp-B*y*pm > .4*y*pm, 'choice of dilution')
    print('trace parameter bookkeeping passed')


if __name__ == '__main__':
    anti_concentration()
    product_cutoff()
    matrix_test()
    parameters()
