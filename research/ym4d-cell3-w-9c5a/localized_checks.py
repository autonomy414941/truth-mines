"""Checks for partial stability with radial compression and marked energy."""
from math import exp, log, pi, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.optimize import root_scalar
from stencil import check, expq, fresh, unit, norm, average, energy, noise_cost


def radius():
    # Spread the interval [s,2s] over [s,rmax] while preserving the
    # Gaussian tangent chart exactly inside. Test radial integrals.
    for d in [3, 9, 18]:
        limit = 8*sqrt(d)
        s = .15
        slope = (limit-s)/s
        B = 4.
        mean = lambda r: r**(d-1)*exp(-B*r*r/2)
        def f(t):
            if t < s:
                return mean(t)
            r = s+slope*(t-s)
            jac = slope*(r/t)**(d-1)
            return t**(d-1)*jac*exp(-B*r*r/2)
        old = quad(mean, 0, limit, epsabs=1.e-14)[0]
        new = quad(f, 0, s, epsabs=1.e-14)[0]+quad(f, s, 2*s, epsabs=1.e-14)[0]
        check(abs(old-new) < 2.e-9*old, 'radial integral')
        for t in np.linspace(s, 2*s, 50):
            logjac = log(slope)+(d-1)*log((s+slope*(t-s))/t)
            check(logjac <= d*log(limit/s)+1.e-12, 'radial determinant cost')
    # Even at unit input, extending beyond the log chart without a
    # penalty is not coercive on the expanded space.
    z = np.zeros((4,4,4,4,4,3))
    z[1,0,0,0,0,0] = 2*pi
    U = expq(z)
    loss = energy(U)+8*noise_cost(average(U), fresh(2))
    check(loss < 1.e-24 and (z*z).sum() > 39, 'full turn in free edge')
    print('radial substitution and full-turn counterexample passed')


def cap():
    # Capping a positive term before interpolation is safe only if the
    # cap itself pays for the local compressed squared norm.
    rng = np.random.default_rng(701)
    n = 96
    s = .17
    for _ in range(300):
        y = rng.uniform(-3*s, 3*s, size=n)
        a = abs(y)
        r = np.where(a <= s, a, np.where(a <= 2*s, s+150*(a-s), 0.))
        energy = np.minimum(r**2, 1.)
        bounded = np.minimum(energy, s*s)+y*y*(a > 2*s)
        check(np.all(bounded >= .25*y*y-1.e-14), 'cap controls compressed variable')
        check(np.all(bounded <= y*y+1.e-14), 'cap gives local upper bound')
        # A telescoping correction with flat second derivative zero
        # produces a negative one-site partial choice.
        g = 2*y*y*(1.-np.exp(-y*y/s**2))
        f = bounded+np.roll(g, -1)-g
        q = .5*y*y
        check(abs(f.sum()-bounded.sum()) < 1.e-12, 'local decomposition')
        direct = np.minimum(f,q).sum()
        if _ == 0:
            check(direct < 0., 'unaveraged partial selection failure')
        # Cube smoothing yields a certifiably small discrete difference
        # of weights, here at most 1/24, paying the whole divergence.
        w0 = (rng.random(n) < .5).astype(float)
        w = sum(np.roll(w0, j) for j in range(24))/24
        mixed = ((1.-w)*q+w*f).sum()
        check(mixed > .15*(y*y).sum(), 'smooth partial stability')
    print('bounded comparison energy and partial switching passed')


def decoupled():
    # Marginal domination by a tiny covariance inflation is enough
    # after separation. A fixed inflation cannot stand in for separation.
    for ell in [2., 5., 12., 25.]:
        L = 30
        idx = np.arange(L)
        cov = np.exp(-ell*abs(idx[:,None]-idx[None]))
        a = np.exp(-ell)
        high = (1.+a)/(1.-a)
        check(np.max(np.linalg.eigvalsh(cov)) <= high+1.e-12, 'row sum inflation')
        # Retaining the diagonal blocks, the log cost is at most C*N*a
        logcost = (L*log(high)-np.linalg.slogdet(cov)[1])/2
        check(logcost < 3*L*a+1.e-13, 'determinant domination')
    # A nearly critical integrable perturbation becomes nonintegrable
    # at exponent 2. No such Holder step may touch the rough factors.
    for c in [.26, .49, .49999]:
        check(.5-c > 0 and .5-2*c < 0, 'rough Holder obstruction')
    print('separated covariance and rough Holder counterexample passed')


def regular():
    # A cubic with a large trace has variance of order D^2 rather
    # than D. Compare x*sum(y_i^2) with a centered color contraction
    # x*sum(y_i*z_i), whose Gaussian variance is exactly D.
    rng = np.random.default_rng(973)
    D = 128
    k = 80000
    x = rng.normal(size=k)
    y2 = rng.chisquare(D, size=k)
    bad = x*y2
    good = x*np.sqrt(y2)*rng.normal(size=k)
    check(abs(bad.var()/(D*D+2*D)-1.) < .03, 'trace variance')
    check(abs(good.var()/D-1.) < .03, 'centered variance')
    # For a rare block the O(D log D) Jacobian can be charged
    # with a fixed surplus for any fixed number of neighbors.
    for K in range(1, 101):
        m = 2**K
        k = K+1
        d = 147*(m**4-1)//15
        s = k**(-8.)
        L = 8*sqrt(d)
        B = d*k**30
        check(B*s*s/k**4 > 5*d*log(L/s), 'rare radial penalty')
    print('observed variance per channel with and without trace',
          round(bad.var()/D,4), round(good.var()/D,4))


def marks():
    # One cell may finance many levels. Use a union of the neighborhoods,
    # preserving the fraction of cost even on partial selections.
    rng = np.random.default_rng(743)
    for l in [1, 2, 5, 64]:
        E = rng.exponential(size=120)
        paid = np.zeros(120, bool)
        marks = 0.
        count = 0.
        for _ in range(l):
            for t in range(0, 120, 3):
                if rng.random() < .35:
                    marks += E[t:t+3].sum()/l
                    paid[t:t+3] = True
                    count += 1.
        check(marks <= E[paid].sum()+1.e-11, 'marked cost domination')
        check(paid.sum() <= 3*count, 'local changed factors')
    print('marked energy comparison passed')


def adjusted():
    # d Gaussian channels coupled to one scalar t. At the origin the
    # cubic trace shifts the center by order d/B, not sqrt(d)/B.
    # E(t,x) = t^2/2 + (1+t) |x|^2/2.
    # Mark one channel by -theta*x_1^2/2, compare exact determinants
    # and the improvement at the reoptimized stationary point.
    for D in [16, 256, 4096, 65536]:
        B = 20*D
        def S(t, theta):
            return .5*(B*t*t+(D-1)*log(1+t)+log(1+t-theta))
        def solve(theta):
            return root_scalar(lambda t: B*t+.5*((D-1)/(1.+t)+1./(1.+t-theta)),
                               bracket=(-.1,.1)).root
        base = solve(0.)
        alt = solve(.3)
        check(abs(base) > .02 and abs(alt-base) < .5/B, 'adjusted center')
        check(abs(S(alt,.3)-S(base,0.)) < 1., 'single rank cost')
        check(abs(S(alt,.3)-S(base,.3)) < .5/B, 'envelope at the stationary point')
        # Eliminate the linear contraction in a weighted mixed Gaussian.
        # Raw variance grows quadratically in D even though the tensor
        # squared norm grows only linearly in D.
        A = 1./(1+base)
        variance = 2*D*A*A
        raw = variance+(D*A)**2
        check(variance < 3*D and raw > D**2, 'normal ordering')
        logratio = log(quad(lambda t: exp(S(alt,.3)-S(t,.3)),
                            -.1,.1,points=[alt])[0]/quad(lambda t: exp(S(base,0.)-S(t,0.)),
                            -.1,.1,points=[base])[0])
        check(abs(logratio) < .1, 'truncated nonlinear model')
    print('stationary center, rank cost and cubic subtraction passed')


def rank_updates():
    rng = np.random.default_rng(824)
    for D in [16, 64, 192]:
        P = rng.normal(size=(D, D))/np.sqrt(D)
        H = np.eye(D)+P@P.T
        for m in [1, 3, 9]:
            L = np.linalg.qr(rng.normal(size=(D, m)))[0].T
            Q = H-.25*L.T@L
            C, C0 = np.linalg.inv(Q), np.linalg.inv(H)
            check(np.linalg.matrix_rank(C-C0,tol=1.e-9) == m, 'resolvent rank')
            delta = np.linalg.slogdet(Q)[1]-np.linalg.slogdet(H)[1]
            check(abs(delta) <= .3*m, 'determinant per active row')
            check(np.linalg.norm(C-C0)**2 <= m, 'localized source norm')
    print('rank updates of determinant and covariance passed')


if __name__ == '__main__':
    adjusted()
    rank_updates()
    radius()
    cap()
    decoupled()
    regular()
    marks()
