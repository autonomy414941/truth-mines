"""Stress tests for the growing-depth Wilson calculation. No Monte Carlo claims."""
from itertools import product, combinations
from math import pi, sqrt
import numpy as np
from stencil import expq, qmul, adj, ONE

D = range(4)
PLANES = list(combinations(D, 2))


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def strip_kernel():
    # Finite Gram matrices for the open-word inequality. The grouped
    # derivatives for all components use ambient quaternion coordinates.
    rng = np.random.default_rng(67332)
    for length in (1, 2, 4):
        x = expq(.08*rng.normal(size=(14, length, 3)))
        beta = 3.5
        k = np.exp(-.5*beta*np.square(x[:, None]-x[None, :]).sum(axis=(2, 3)))
        def output(assign):
            p = ONE
            for i in range(length):
                u = x[:, i] if i not in assign else np.broadcast_to(np.eye(4)[assign[i]], (len(x), 4))
                p = qmul(p, u if i % 2 == 0 else adj(u))
            return p
        w = output({})
        err = np.square(w[:, None]-w[None, :]).sum(axis=-1)
        extra = np.zeros_like(err)
        for s in range(1, length+1):
            for idx in combinations(range(length), s):
                for axes in product(D, repeat=s):
                    m = output(dict(zip(idx, axes)))
                    extra += (m@m.T)/beta**s
        check(np.linalg.eigvalsh(k*(extra-err)).min() > -1.e-10, 'open-word Gram')
        check(np.max(abs(np.diag(extra)-((1+4/beta)**length-1))) < 1.e-10, 'multilinear count')
        check(np.linalg.eigvalsh(4*k-np.sqrt(k)).min() > -1.e-10, 'single-link order')
    print('open-word Gram and Gaussian joining checks passed')


def square(v):
    y = ONE
    for i in range(4):
        y = qmul(y, v[i] if i < 2 else adj(v[i]))
    return y


def score_test():
    # A positive square traversed as 0,1,-2,-3. The derivative for an
    # inverse link is inserted AFTER that link, not before it.
    rng = np.random.default_rng(8435)
    a = rng.normal(size=(4, 3))
    v = rng.normal(size=(4, 3))
    errors = []
    wrong = []
    signs = np.array([1, 1, -1, -1])
    for scale in (.02, .01, .005, .0025):
        links = expq(a*scale)
        F = square(links)[1:]
        h = 1.e-5
        first = square(qmul(expq(v*h), links))
        back = square(qmul(expq(-v*h), links))
        exact = -(first[0]-back[0])/(2*h)
        vsum = 0.
        alpha = np.zeros(3)
        pre = ONE
        chosen = signs@v
        mistake = chosen.copy()
        for i in range(4):
            mistake += 2*signs[i]*np.cross(alpha, v[i])
            if signs[i] == -1:
                alpha -= links[i, 1:]
                pre = qmul(pre, adj(links[i]))
            chosen += 2*signs[i]*np.cross(alpha, v[i])
            vsum += signs[i]*qmul(qmul(pre, np.r_[0., v[i]]), adj(pre))[1:]
            if signs[i] == 1:
                alpha += links[i, 1:]
                pre = qmul(pre, links[i])
        check(abs(exact-vsum@F) < 1.e-8, 'exact score')
        errors.append(np.linalg.norm(vsum-chosen))
        wrong.append(np.linalg.norm(vsum-mistake))
    check(errors[0]/errors[-1] > 50 and wrong[0]/wrong[-1] < 12, 'first-order score correction')
    print('correct score residuals vs misplaced inverse insertion', list(map(float, errors)), list(map(float, wrong)))


def divergence_test():
    # Three links out of a framed square, and a test of the skew trace.
    # Derivatives in a tree frame have the form m*e_c + O(|1-U|).
    rng = np.random.default_rng(8512)
    v = rng.normal(size=3)
    logs = rng.normal(size=(3, 3))
    errs = []
    for delta in (.04, .01, .0025):
        links = expq(delta*logs)
        def frame(u):
            # A signed path, ending with inverse of the last edge.
            return qmul(qmul(u[0], u[1]), adj(u[2]))
        H = 1.e-5
        columns = []
        for c in np.eye(3):
            vals = []
            for s in [1., -1.]:
                tmp = links.copy()
                tmp[0] = qmul(expq(c*H*s), tmp[0])
                vals.append(frame(tmp)[1:])
            columns.append((vals[0]-vals[1])/(2*H))
        J = np.stack(columns)
        errs.append(abs(np.trace(np.cross(J, v))))
        check(np.trace(J) > 2., 'test must see scalar trace')
    check(errs[0] > 12*errs[-1], 'traceless cancellation')
    print('commutator divergence residuals', list(map(float, errs)))


def hodge():
    # Compute d^* d K b = d^* b for non-closed b, including nonzero means.
    rng = np.random.default_rng(423)
    l = 12
    freq = np.expm1(2j*np.pi*np.arange(l)/l)
    h = [freq.reshape((1,)*i+(l,)+(1,)*(3-i)) for i in D]
    s = sum(abs(x)**2 for x in h)
    s[(0,)*4] = 1.
    b = [np.fft.fftn(rng.normal(size=(l,)*4)+1.) for _ in PLANES]
    def divergence(f):
        p = [np.zeros_like(f[0]) for _ in D]
        for a, (i, j) in zip(f, PLANES):
            p[i] -= np.conj(h[j])*a
            p[j] += np.conj(h[i])*a
        return p
    def curl(v):
        return [h[i]*v[j]-h[j]*v[i] for i, j in PLANES]
    y = divergence(b)
    projections = curl([a/s for a in y])
    check(np.max(abs(np.array(y)-divergence(projections))) < 1.e-10, 'Hodge projection')
    check(np.linalg.norm(np.array(projections)-b) > 10, 'must retain nonexact part')
    # Symbol of d^*d has no constant or first-degree moment. A one-sided
    # first difference, by contrast, produces a first-order cutoff loss.
    print('Hodge error', np.max(abs(np.array(y)-divergence(projections))))


def gaussian_signal(n, lag, degree=10, stride=4):
    # Independent quadrature after integrating over the time Fourier variable.
    # The continuum limit uses n=None, otherwise n is the coarse stride.
    rules = [np.polynomial.legendre.leggauss(m) for m in (160, 64, 64)]
    cap = 20. if n is None else min(20., pi*n)
    layout = lambda i, a: a.reshape((1,)*i+(len(a),)+(1,)*(2-i))
    z = [layout(i, cap*(x+1)/2) for i, (x, _) in enumerate(rules)]
    weights = np.prod(np.broadcast_arrays(*(layout(i, cap*w/(2*pi)) for i, (_, w) in enumerate(rules))), axis=0)
    if n is None:
        s = [t*t for t in z]
        r = np.sqrt(sum(s))
        time = np.exp(-lag*r)/(2*r)*(np.sinh(r/2)/(r/2))**4
        tri = [np.sinc(p/(2*pi)) for p in z]
    else:
        s = [(2*n*np.sin(t/(2*n)))**2 for t in z]
        omega = 2*np.arcsinh(np.sqrt(sum(s))/(2*n))
        time = np.exp(-n*lag*omega)/(2*n*np.sinh(omega))*(np.sinh(n*omega/2)/(n*np.sinh(omega/2)))**4
        tri = [np.sinc(p/(2*pi))/np.sinc(p/(2*pi*n)) for p in z]
    window = tri[0]**6*tri[1]**6*tri[2]**4*np.sin(stride*z[0]/2)**(2*degree)
    return float(np.sum(weights*window*(s[0]+s[1])*time))


def exponents():
    from fractions import Fraction as Q
    # R = beta^(1/6) at the borderline. T = R^(7/6).
    t = Q(7, 6)
    costs = {'first cutoff': 2+10*(1-t)-t/2,
             'second score': 3+Q(5, 2)*t-6,
             'commutator divergence': 3+Q(3, 2)*t-6,
             'random-direction test': 1+Q(3, 2)*t-3,
             'uncorrected score': Q(7, 2)-3}
    check(all(v < 0 for key, v in costs.items() if key != 'uncorrected score') and
          costs['uncorrected score'] > 0, 'power bookkeeping')
    print('borderline powers', {k: str(v) for k, v in costs.items()})


def nonlinear():
    from stencil import average, unit, OFFSETS, E, sample, move
    def linear(u):
        shape = tuple(n//2 for n in u.shape[:4])
        out = np.zeros(shape+(4, 3))
        con = np.zeros(shape+(3,))
        stem = {}
        for z in OFFSETS:
            k = sum(map(abs, z))
            stem[z] = np.zeros_like(con)
            if k:
                for i in D:
                    if z[i]:
                        prev = tuple(z-z[i]*E[i])
                        edge = sample(u, prev if z[i] == 1 else z, i)
                        stem[z] += (stem[prev]+z[i]*edge)/k
            c = 2**(-4-k)
            con += c*stem[z]
            for i in D:
                out[..., i, :] += c*(sample(u, z, i)+sample(u, z+E[i], i))
        for i in D:
            out[..., i, :] += con-move(con, i)
        return out
    rng = np.random.default_rng(75390)
    v, e, f = [rng.normal(size=(n,)*4+(4, 3)) for n in (8, 4, 2)]
    target = linear(linear(v)+e)+f
    errs = []
    for delta in (.012, .006, .003):
        u = expq(delta*v)
        for noise in (e, f):
            u = qmul(expq(delta*noise), unit(average(u)))
        errs.append(float(np.max(abs(u[..., 1:]-delta*target))))
    check(errs[0]/errs[-1] > 14 and errs[0]/errs[-1] < 18, 'nonlinear Duhamel order')
    print('two-step compact/linear discrepancies', errs)



if __name__ == '__main__':
    nonlinear()
    strip_kernel()
    score_test()
    divergence_test()
    hodge()
    exponents()
    vals = [gaussian_signal(n, 4) for n in (1, 2, 4, 8, 16, 32, None)]
    check(min(vals) > 0 and abs(vals[-2]/vals[-1]-1) < .001, 'buffered positive signal')
    print('dyadic magnetic covariance followed by continuum comparison', vals)
