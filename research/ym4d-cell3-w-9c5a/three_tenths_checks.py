"""Exact power checks, derivative tails, and three Hodge corrections."""
from fractions import Fraction as Q
import numpy as np

from stencil import ONE, adj, check, expq, qmul, unit


def exponents():
    # Terms R^r T^t B^-b at T~B^(2/5). Compare with R^(5/3)/sqrt(B)
    # for both ends of 0 <= log_B(R) <= 3/10. A log is permitted with slack.
    H = Q(1, 2)
    terms = {}
    def add(name, r, t, b, log=False):
        for x in (Q(0), Q(3, 10)):
            exp = r*x+Q(2, 5)*t-b
            target = Q(5, 3)*x-H
            check(exp <= target and (not log or exp < target), name)
        terms[name] = target-exp
    add('initial replacement', Q(5, 3), 0, H)
    add('cutoff curl', 2, -3*H, 0)
    add('first absolute remainder', 2, 1, 1)
    add('third cross residual', 2, 7*H, 2)
    add('second kernel trace', 2, 1, 1)
    add('third kernel trace', 2, 1, 3*H, True)
    add('second kernel after correction', 2, 3*H, 3*H)
    add('propagated nonlinear links', 1, 0, H)
    # For the log m factor the inequality log(2m) <= C m^(2/3) is used.
    # g_k ~ R^2 H^{-a_k} B^{-k/2}. Summing over four-dimensional shells
    # up to T gives 4-a_k=t for the l1 norm.
    for i, a in enumerate([3, 5*H, 3*H, H]):
        z = i*H
        add(f'local Taylor {i}', 2, 4-a, z+1)
        add(f'self-frame {i}', 2, 4-a, z+1)
        if i > 0:
            add(f'cutoff A {i}', 2, 2-a, z)
            add(f'cutoff Q {i}', 2, 3-a, z+H)
            add(f'face variation {i}', 4-a, 0, z)
        if i == 0:
            # The leading frame velocity must first be paired by parts
            # using its signed first difference. Absorption of log(2R)
            # uses R log(2R) <= C R^(5/3).
            add('frame zero signed', Q(5, 3), 0, H)
            add('frame zero error', 2, H, 1)
        elif a > 1:
            add(f'frame path {i}', 5-a, 0, z+H)
        else:
            add(f'frame path {i}', 4, 1-a, z+H)
    critical = [name for name, d in terms.items() if d == 0]
    print('number of terms and critical endpoint powers', len(terms), critical)
    x, t = Q(3, 10), Q(2, 5)
    rejected = [2*x-H, 2*x+Q(5, 2)*t-Q(3, 2),
                2*x+3*H*t-1, 2*x+t+H*t-1, 2*x-H]
    check(all(d > 0 for d in rejected), 'omitted cancellations')
    print('loss exponents with naive Q, two corrections, crude trace, old prefix, crude frame',
          list(map(str, rejected)))


def path_load():
    # Scale-weighted visits d^(1/2) p^d. A shift is needed to bound the
    # majorant near a prescribed edge. Include one lattice scale at the origin.
    for k in (5, 12, 24, 50, 90, 165):
        r = 2.**np.arange(k+1)
        d = r[:, None]
        mass = (np.sqrt(d)*np.minimum(d, r)*np.minimum(1., (r/d)**3)).sum(axis=0)
        check(max(mass/r**1.5) < 5 and (mass/r**3).sum() < 9, 'weighted path kernel')
        unweighted = (np.minimum(d, r)*np.minimum(1., (r/d)**3)).sum(axis=0)
        check((unweighted/r**2).sum() < 8 and (unweighted/r).sum() <= 4*(k+1),
              'two and three kernel loads')
    # Prefix weights can be grouped before differentiating one late
    # occurrence, even if earlier incoming products do not commute.
    rng = np.random.default_rng(7853)
    pre = expq(.33*rng.normal(size=(57, 3)))
    X = expq(.11*rng.normal(size=(3,)))
    Z = expq(.09*rng.normal(size=(3,)))
    w = rng.uniform(size=len(pre))
    w /= w.sum()
    for sign in (1, -1):
        for rev in (True, False):
            v = np.r_[0., rng.normal(size=3)]
            word = qmul(X, expq(sign*1.e-4*v[1:]))
            if rev:
                word = adj(word)
            lhs = w@qmul(qmul(pre, word), Z)
            rhs = qmul(qmul(w@pre, word), Z)
            check(np.max(abs(lhs-rhs)) < 1.e-14, 'grouped occurrence')
            bad = qmul(qmul(unit(w@pre), word), Z)
            check(np.linalg.norm(lhs-bad) > .03, 'premature normalization')
    print('weighted and unweighted path charges, grouping passed')


def hodge_corrections():
    # Finite model of D K = I with nested cutoffs. Include the derivative
    # commutator exactly, even for a source vanishing at the outer cutoff.
    rng = np.random.default_rng(3020)
    n = 80
    D = 2*np.eye(n)-np.diag(np.ones(n-1), 1)-.5*np.diag(np.ones(n-1), -1)
    B = rng.uniform(-.06, .06, size=n)[:, None]*np.roll(np.eye(n), 1, axis=0)
    x = np.abs(np.arange(n)-n//2)
    initial = rng.normal(size=n)*(x <= 3)
    previous = initial
    total = np.zeros(n)
    residual = np.zeros(n)
    for j in range(4):
        cutoff = np.clip(3+8*(j+1)-x, 0., 1.)
        v = np.linalg.solve(D, previous)
        g = cutoff*v
        residual += D@g-cutoff*(D@v)
        total += g
        previous = -B@g
    check(np.linalg.norm((D+B)@total-initial-residual+previous) < 1.e-13,
          'three corrections and all cutoffs')
    check(np.linalg.norm(residual) > 1.e-5 and np.linalg.norm(previous) > 1.e-10,
          'missing residual foil')
    print('toy operator: commutator and final residual',
          float(np.linalg.norm(residual)), float(np.linalg.norm(previous)))


if __name__ == '__main__':
    exponents()
    path_load()
    hodge_corrections()
