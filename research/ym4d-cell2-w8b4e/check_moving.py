"""Checks on shrinking-endpoint paths, exact cone coefficients, and foils."""
from cmath import phase, exp
from math import pi, sin, tan, log
from random import Random
import mpmath as mp


def need(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def paths():
    rng = Random(503244)
    rho = .04
    eta = .009
    trials = 0
    for delta in (.2, .03, .0001, 1.e-7, 1.e-11):
        for count in (1, 3, 10, 50):
            a = [1-.77*delta+1.e-90j]
            for j in range(count-1):
                if j % 2:
                    a.append(rng.uniform(.05, 1-delta/7)*exp(2j*pi*rng.random()))
                else:
                    d = delta*.25*(2/delta)**rng.random()
                    a.append(1-d+1j*rng.uniform(-.5, .5)*d)
            need(all(rho <= abs(z) < 1-delta/8 for z in a))
            # The fixed endpoint and the Euclidean numerator bound both fail.
            need(log(delta/abs((1-.77*delta)-a[0])) > 100)
            if delta < 1.e-7:
                need(log(2/abs((1-delta)-a[0])) > 20)

            def angle_cost(th):
                return sum(log(3/abs(sin(th+phase(1-z)))) for z in a)
            def end_cost(r):
                return sum(log(3*delta / min(delta, abs(r-z.real))) for z in a)
            th = min([eta*rng.uniform(-1, 1) for _ in range(256)], key=angle_cost)
            rs = [1-delta*rng.uniform(.50, 1) for _ in range(256)]
            r = min((s for s in rs if all(s != z.real for z in a)), key=end_cost)
            need(angle_cost(th) < count*(log(3)+pi*log(2)/(2*eta)))
            need(end_cost(r) < count*(1+log(12)))
            for j in range(41):
                u = j/40.
                t = 1-(1-r)**u
                for z, bound in ((1j*tan(th)*u, count*log(4/rho)),
                                 (t+1j*(1-t)*tan(th), angle_cost(th)),
                                 (r+1j*(1-r)*tan(th)*u, end_cost(r))):
                    need(abs(z) <= 1-3*delta/8+1.e-15)
                    loss = sum(log(abs((1-b.conjugate()*z)/(z-b))) for b in a)
                    need(loss <= bound+1.e-5*count, z, delta, loss, bound)
                    trials += 1
    print("three-leg tests", trials, "including relative gaps through 1e-11")


def image(p, mu, scale, width, A, S, s):
    # s is the principal log of 2/(1-u).
    def w(s):
        v = 1+(s+p*mu*mp.log1p(s/A))/A
        return (mp.exp(width*s)*(1+mp.exp(s)/S)**(1/p-width)*v**mu)
    w0 = w(mp.log(2))
    x = w(s)
    return scale*(x+1-w0*(w0+1)/x)


def maps():
    mp.mp.dps = 70
    count = 0
    for p, mu in ((mp.mpf(2), 0), (mp.mpf('3.89'), 0),
                  (mp.mpf(4), mp.mpf('1.26')), (mp.mpf(4), 2)):
        A = mp.mpf('1e5')
        S = mp.exp(2000)
        a = mp.mpf('.00003')
        h = mp.mpf('.01')
        def chart(s):
            return image(p, mu, a, h, A, S, s)
        need(abs(chart(mp.log(2))) < mp.mpf('1e-64'))
        need(0 < mp.diff(chart, mp.log(2)) < 1)
        for t in (.1, 1, 10, 500, 1000, 2000, 10000, 10**6, 10**9):
            t = mp.mpf(t)
            for f in (-1, -.9, -.55, 0, .55, .9, 1):
                s = t+1j*f*mp.acos(mp.exp(-t))
                z = chart(s)
                r = abs(z)
                if r > 1:
                    need(abs(mp.arg(z)) <= mp.pi/(2*p)*(1+mu/mp.log(r))+mp.mpf("1e-62"), p,mu,t,f,mp.arg(z))
                if r < .005:
                    pass
                elif r <= 6:
                    need(abs(mp.arg(z)) < .02)
                v = A+s+p*mu*mp.log1p(s/A)
                g = h+(1/p-h)/(1+S*mp.exp(-s))+mu*(1+p*mu/(A+s))/v
                need(g.real > 0 and s.imag*z.imag >= 0)
                count += 1
    # Naive subtractive shift fails at the exact angle. No fixed small
    # disk absorbs the outside part of this translated cone.
    for p in (2, mp.mpf('3.9'), 4):
        for t in (10, 50, 100):
            s = t+1j*mp.acos(mp.exp(-t))
            need(mp.arg(mp.exp(s/p)-1) > mp.pi/(2*p))
    # A single logarithm overshoots the desired log angle eventually,
    # even though its first-order asymptotic opening looks right.
    p, mu = mp.mpf(4), mp.mpf('1.26')
    t = mp.exp(500)
    s = t+1j*mp.pi/2
    with mp.workdps(550):
        s = t+1j*mp.pi/2
        old = s/p+mu*mp.log1p(s/40)
        new = s/p+mu*mp.log1p((s+p*mu*mp.log1p(s/40))/40)
        target = lambda v: mp.pi/(2*p)*(1+mu/v.real)
        need(old.imag > target(old) and new.imag < target(new))
    print("cone charts", count, "outward shift and single log foils passed")


def thresholds():
    mp.mp.dps = 65
    # A single example tests why n delta must beat log n for polynomial
    # log envelopes, but only a constant for a bounded analytic function.
    t = mp.mpf('1e6')
    nlog = 2*t
    for mu in (mp.mpf('.9'), mp.mpf(1), mp.mpf('1.1'),
               mp.mpf('1.25'), mp.mpf('1.4')):
        scaled = mp.mpf('.001')*t**(4*(mu-1))
        logF = mp.log(2)+nlog-3*scaled
        need((logF > 0) == (mu <= mp.mpf('1.25')))
    # Failure of the critical exponents with arbitrarily small chart
    # coefficient. Values use log(n delta), avoiding huge powers of L.
    for p in (mp.mpf('3.9'), 4, mp.mpf('4.01')):
        v = (2-p/2)*t - p*mp.log(t)
        need((v > 0) == (p < 4))
    print("power and logarithmic threshold checks passed")


if __name__ == "__main__":
    paths()
    maps()
    thresholds()
