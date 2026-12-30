"""Single-staple tests, exact constants and periodic Wilson geometry checks."""
from fractions import Fraction as F
from math import pi, log, sqrt
from itertools import product
from collections import Counter
import numpy as np
import mpmath as mp


def need(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def constants():
    # y <= 11/(12 pi) < .292, sin(6y)/(6y) is decreasing and positive.
    Y = F(292, 1000)
    need(F(11, 12)/F(3141, 1000) < Y)
    r = 6*Y
    sinc = 1-r**2/6+r**4/120-r**6/5040
    d = F(31, 100)
    need(sinc > 0 and sinc**2 > d)
    xmax2 = d*Y**2/4
    need(xmax2 < F(1, 100))
    need(F(1, 2)/(4+27*xmax2)-F(1, 32) >= F(1, 16))
    need(F(3, 1)*d/16/(1+216*d*Y**2/16) > F(1, 60))
    need(3*d/54 > F(1, 60))
    # Exact Haar fourth moment for a sum of six S^3 unit vectors.
    r4 = 36+4*15*F(1, 4)
    need(r4 == 51 and r4/6 == F(17, 2))
    # Simple uniform bound at B=2.18 and critical width, L=28.
    x = F(218, 100)
    V = 28**4
    ylo = F(11, 12)/F(22, 7)
    eta = 3*d*ylo**2*V/((1+9*x)*(8+6*x))
    need(eta > 110)
    print("sinc^2 lower", float(sinc**2), "L28 attenuation exponent lower", float(eta))
    print("uniform log10 RMS-one sample floor",(2*float(eta)+log(1-np.exp(-220)))/log(10))


def moments():
    mp.mp.dps = 60
    def moment(t):
        return 2*mp.besseli(1, t)/t if t else mp.mpf(1)
    for t in (mp.mpf(10)**j for j in range(-8, 10)):
        m = mp.besseli(2, t)/mp.besseli(1, t)
        v = 1-3*m/t-m*m
        need(1/(4+mp.mpf('.75')*t*t) <= v)
        need(m >= t/(2+mp.sqrt(4+t*t)))
        need(t*t/(8+2*t) <= mp.log(moment(t)) <= min(t,t*t/8))
        if t > 10:
            need(v < 3/(t*t))
    # A tempting variance lower bound has the right coefficient at infinity
    # but the wrong side at intermediate arguments.
    m = mp.besseli(2, 20)/mp.besseli(1, 20)
    need(1-3*m/20-m*m < 1/(4+mp.mpf(2)/3*400))
    print("real Bessel barriers, including failed asymptotically tight foil passed")


def series(w):
    term = np.ones_like(w)
    total = np.ones_like(w)
    z = w*w/4
    for k in range(1, 225):
        term *= z/(k*(k+1))
        total += term
        if np.max(np.abs(term/total)) < 1.e-17:
            return total
    raise ArithmeticError("Bessel range")


def complex_grid():
    d = .31
    r = np.linspace(.02, 6., 83)
    tests = 0
    for x in np.geomspace(.003, 22, 80):
        t = r*x
        M = np.log(series(t))
        for y in np.linspace(.005, 11/(12*pi), 16):
            z = (x+1j*y)*r
            W = np.log(abs(series(z)))
            rhs = M-.5*d*(r*y)**2/(4+.75*t*t)
            need(np.max(W-rhs) < 2.e-13, x, y)
            if x*x < d*y*y/4:
                need(np.max(W+d*y*y*r*r/16) < 2.e-13)
            else:
                gamma = min(1., d*y*y/(x*x*(1+9*x)))
                need(np.max(W-(1-gamma)*M) < 2.e-13)
            tests += len(r)
    print(tests, "complex single-staple inequalities passed")


def geometry():
    # A temporal checkerboard integrates exactly V/2 links. Verify the
    # incidence relation against every oriented plaquette.
    for L in (4, 6, 8):
        sites = list(product(range(L), repeat=4))
        even = {a for a in sites if sum(a[1:]) % 2 == 0}
        nn = Counter()
        for a in sites:
            for k in (1, 2, 3):
                b = list(a)
                b[k] = (b[k]+1) % L
                b = tuple(b)
                need((a in even) != (b in even))
                nn[tuple(sorted((a, b)))] += 1
        need(max(nn.values()) == 1)
        inc = Counter(s for e in nn for s in e)
        need(len(even)*2 == L**4 and set(inc.values()) == {6})
        # Toggling all links by site parity is not the all-plaquette flip.
        for a in sites:
            for i in range(3):
                for j in range(i+1,4):
                    s = lambda x, u: (-1)**sum(x[:u])
                    f = lambda x, u: tuple((t+(r==u))%L for r,t in enumerate(x))
                    need(s(a,i)*s(f(a,i),j)*s(f(a,j),i)*s(a,j) == -1)
    print("periodic incidence, read-six neighborhoods and sign reversal passed")


if __name__ == "__main__":
    constants()
    moments()
    complex_grid()
    geometry()
