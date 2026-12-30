"""Three-value derivative, capped charts and two sharpness diagnostics."""
import numpy as np
import mpmath as mp
from math import pi, log, exp


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def b(a, z):
    return (z-a)/(1-np.conjugate(a)*z)


def derivative():
    # Check every local order in a finite list. At a pole or either
    # finite target, the cubic differential has order m-3.
    mp.mp.dps = 100
    h = mp.mpf('.001')
    for m in (1, 2, 3, 4, 8, 15):
        for a in (mp.mpf('.5'), mp.mpf(1), None):
            def ratio(z):
                if a is None:
                    y, p = z**(-m), -m*z**(-m-1)
                else:
                    y, p = a+z**m, m*z**(m-1)
                return p**3/((y-1)**2*(y-mp.mpf('.5'))**2)
            # Ratio after removal of the predicted local power stays finite.
            for r in (h, h/10):
                v = abs(ratio(r)/r**(m-3))/m**3
                check(mp.mpf('.9') < v < mp.mpf('4.2'), m, a, v)
    # Omitting just two values does not bound the derivative.
    for j in (1, 10, 1000):
        f = lambda z: (1-mp.exp(-j*z))/2
        check(abs(mp.diff(f, 0)-mp.mpf(j)/2) < mp.mpf('1e-90'))
    print("local cubic orders and two-value derivative foil passed")


def charts():
    c = 11/(3*pi**2)
    alpha = 51/121
    H = pi/4
    e = .08
    A = 41
    d = e*log(2)+(1-e)*np.log1p(np.exp(-A))
    D = (1-e)*A+d
    x = np.linspace(-25, 90, 720)
    for f in np.linspace(-1, 1, 81):
        y = H*f
        z = x+1j*y
        def tau(z):
            return e*np.log1p(np.exp(z))+(1-e)*np.log1p(np.exp(z-A))-d
        def dt(z):
            return e/(1+np.exp(-z))+(1-e)/(1+np.exp(A-z))
        w = tau(z)
        check(np.all(w.real >= -d) and np.all(dt(z).real > 0))
        check(np.all(w.real <= tau(x)+5.e-14))
        check(np.max(abs(w.imag)) <= abs(y)+5.e-14)
        check(np.max(abs(w.imag[w.real <= 2])) < .064)
    mp.mp.dps = 80
    c = 11/(3*mp.pi**2)
    for lam in (mp.mpf('0'), mp.mpf(51)/121, mp.mpf(51)/121+mp.mpf('.5')):
        def w(t, C):
            a = mp.mpf(51)/121
            x = t+a*mp.log(t)-C/c
            # Stable evaluations out to arbitrarily large real parts.
            def tau(z):
                return z-D+e*mp.log1p(mp.exp(-z))+(1-e)*mp.log1p(mp.exp(-z+A))
            return mp.findroot(lambda z: tau(z)+lam*mp.asinh(tau(z)/2)-x,
                               (x+D-lam*mp.log(t), x+D-lam*mp.log(t)+1))
        for t in (mp.mpf('1e4'), mp.mpf('1e8'), mp.mpf('1e12')):
            w0 = w(t, 0)
            for C in (1, 8, 16, 18):
                z = w(t, C)
                # n*(1-tanh(z)/tanh(w0)) without subtracting close numbers.
                y = 2*(mp.exp(2*(t-z))-mp.exp(2*(t-w0)))
                y /= (1+mp.exp(-2*z))*(1-mp.exp(-2*w0))
                approx = 2*mp.exp(-2*D)*t**(2*(lam-mp.mpf(51)/121))*mp.expm1(2*C/c)
                check(abs(y/approx-1) < 200*mp.log(t)/t)
    print("soft cap map, 58,320 grid values and 36 large-length inversions passed")


def sharp():
    # Product of conjugate disk factors. Count three kinds of special
    # points via winding numbers of zero-free boundary values.
    for n in (48, 128, 300):
        for delta in (.04, .12, .23):
            a = 1-delta+.5j*delta
            m = int(np.ceil(20*n*delta))
            eps = .25
            u = np.linspace(1-delta, 1, 401)
            g = u*(.1+.9*u**2)
            logv = log(eps)+n*np.log(g)-2*m*np.log(abs(b(a, u)))
            check(min(logv) >= log(eps)-1.e-10)
            # Only m vs n*delta is important. Take a fine adaptive grid
            # on the circle because the two factors turn at rate 1/delta.
            v = np.exp(2j*pi*np.linspace(0, 1, 800*n+1))
            g = v*(.1+.9*v**2)
            r = (b(a, v)*b(a.conjugate(), v))**m
            for j in (1, 2):
                den = r+j*eps*g**n
                winding = np.unwrap(np.angle(den))
                number = (winding[-1]-winding[0])/(2*pi)
                check(abs(number-2*m) < 1.e-8)
                check(min(abs(den)) > .49999)
    print("order n delta example, 18 boundary root counts passed")


def drifting():
    # Uniformly bounded number of exceptional points, but a narrow real
    # peak at any chosen distance scale. Stable formulas use u=1-t/n.
    for n in (10000, 10**7, 10**12):
        for d in (1., 2., 5.):
            r = 1-d/n
            e = exp(-2*d)/100
            def q(t):
                return .08*exp(n*(np.log1p(-t/n)-np.log1p(-d/n)))*e**2/((t-d)**2+e**2)
            check(.16*exp(-n*np.log1p(-d/n))*e**2 < d*d-e*e)
            check(abs(q(d)-.08) < 1.e-15 and q(d+.1*e) > .075)
            check(q(d+1) < .001)
            check(r >= .5)
    # Explicit density schedule for a few sample offsets.
    for target in (1., 1.125, 2.5, 3.625):
        values = []
        for k in (9, 15, 33, 50):
            d = 1+round((target-1)*2**k)/2**k
            n = 4**k
            r = 1-d/n
            e = exp(-2*d)/100
            v = .08*exp(n*(np.log1p(-target/n)-np.log1p(-d/n)))*e**2/((target-d)**2+e**2)
            values.append(v)
        check(min(values) > .075)
    print("drifting six-point foil passed")

def cost_tail():
    rng = np.random.default_rng(70053)
    x = np.linspace(.50001, .99999, 10000)
    for count in (1, 3, 16, 100):
        roots = rng.uniform(.4, 1.1, count)
        # Put all defects near the same endpoint, then spread them out.
        for mode in (roots, .7+roots*1.e-7):
            t = np.clip(np.abs(x[:, None]-mode), 1.e-300, 1)
            cost = np.sum(np.log(3/t), axis=1)
            lhs = np.mean(np.exp(cost/(2*count)))
            check(lhs < 10)
            for v in (1, 2, 4, 6):
                check(np.mean(cost > 2*count*v) <= 10*np.exp(-v))
    # With N bounded by t^rho/log t, an offset makes the exponent a
    # large multiple of log t even at very small positive rho.
    for rho in (.05, .3, .9):
        for logt in (100, 1000, 10000):
            if rho*logt < log(logt):
                continue
            logN = rho*logt-log(logt)
            check(abs(exp(rho*logt-logN)/logt-1) < 1.e-10)
    print("averaged pole penalties and dyadic summability scaling passed")


if __name__ == "__main__":
    derivative()
    charts()
    sharp()
    drifting()
    cost_tail()
