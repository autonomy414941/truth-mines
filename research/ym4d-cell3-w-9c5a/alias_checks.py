"""Two independent computations of the reflection obstruction.

The roots of unity are averaged in Q[z]/(z^m+1) for contact terms.
A rational enclosure gives a bounded two-time gauge-invariant test at m=4.
The floating point check uses a periodic temporal Fourier sum instead.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, log, pi, sin, sinh, asinh, exp


def ensure(p, where):
    if not p:
        raise ArithmeticError(where)


def h(n, s):
    return Q(max(0, n-abs(s)), n*n)


@lru_cache(None)
def c(n, s):
    return sum(h(n, t)*h(n, s-t) for t in range(1-n, n))


def noise1(k):
    return sum((c(n, 0)-2*c(n, n))*c(n, n) for n in (2**r for r in range(k)))


def contact(k):
    m = 2**k
    # The Laurent coefficients of the temporal and spatial mask squared.
    w = [Q(0)]*m
    for i in range(2-2*m, 2*m-1):
        q, j = divmod(i, m)
        w[j] += (-1 if q % 2 else 1)*c(m, i)
    ensure(w[0] == Q(m*m+2, 3*m**3), 'spatial mean')
    # The average at z^m=-1 is the constant coordinate. H=4-z-1/z.
    u, v = [0]*m, w
    penalty = Q(0)
    for j in range(1, m-1):
        penalty += v[0]*c(m, m+j)
        zv = [-v[-1]]+v[:-1]
        inv = v[1:]+[-v[0]]
        u, v = v, [4*x-y-z-p for x, y, z, p in zip(v, zv, inv, u)]
    return penalty, noise1(k)


def sqrt_bounds(x, digits=30):
    d = 10**digits
    n = isqrt(x.numerator*d*d//x.denominator)
    return Q(n, d), Q(n+1, d)


def two_step_bounds():
    # cos(theta) is +/- sqrt(1/2), each twice. Propagator is increasing
    # in cos(theta), including the spatial weight and each transfer power.
    low, high = sqrt_bounds(Q(1, 2))
    def sum_at(z, lower):
        omega_cosh = 2-z
        omega_sinh = sqrt_bounds(omega_cosh**2-1)[int(lower)]
        root = 1/(omega_cosh+omega_sinh)
        w = 1/(8*(1-z))**2
        return [w*sum(c(4, j)*root**abs(4*t+j) for j in range(-6, 7))
                /(4*omega_sinh) for t in (1, 2, 3)]
    def ends(lower):
        x = sum_at(low if lower else high, lower)
        y = sum_at(-high if lower else -low, lower)
        return [(a+b+(noise1(2)/8 if t == 0 else 0)) for t, (a, b) in enumerate(zip(x, y))]
    lo, hi = ends(True), ends(False)
    ensure(all(0 < l <= u and u-l < Q(1, 10**25) for l, u in zip(lo, hi)), 'enclosure')
    ensure(hi[0] < Q(1, 100) and max(hi) == hi[0], 'small correlation')
    # For f(y)=exp(-|y|^2), common factors divide out. Use 1 <=
    # ((1-z)^(-3/2)-1)/(1.5 z) <= (1-z)^(-5/2) for z <= 1/2500.
    infl = Q(251, 250)
    ensure(infl**2 * (1-Q(1, 2500))**5 > 1, 'bounded-function correction')
    check = infl*(hi[0]**2+400**2*hi[2]**2)-800*lo[1]**2
    ensure(check < -Q(6, 10**6), 'strictly negative bounded test')
    print('C(1..3) for m=4', [float(l) for l in lo])
    print('bounded test upper bound after positive rescaling', float(check))
    return lo, hi


def fourier(k, gamma, nt=64):
    import numpy as np
    t = np.arange(nt)*2*np.pi/nt
    f = np.zeros(nt)
    for j in range(k+1):
        n = 2**j
        px = (np.pi+2*np.pi*np.arange(n))/n
        pt = (t[:, None]+2*np.pi*np.arange(n))/n
        def w(p):
            return (np.sinc(n*p/(2*np.pi))/np.sinc(p/(2*np.pi)))**4
        if j == k:
            for a in px:
                f += w(a)*(w(pt)/(4*np.sin(pt/2)**2+4*sin(a/2)**2)).sum(1)/n**2
        else:
            f += w(pt).sum(1)*w(px).sum()/n**2/gamma
    return np.fft.ifft(f).real[:7]


def tail(k, t):
    m = 2**k
    csum = 0.
    for j in range(m):
        p = (pi+2*pi*j)/m
        omega = 2*asinh(sin(p/2))
        # Avoid raising the temporal inverse filter to an exponentially large power.
        factor = (1-exp(-m*omega))**4/(32*m*sinh(omega)*(m*sin(p/2))**8)
        csum += factor*exp((2-t)*m*omega)
    return csum


def main():
    lo, hi = two_step_bounds()
    for k in (1, 2, 3, 4, 5, 6):
        a, b = contact(k)
        print('m', 2**k, 'overlap penalty', float(a), 'propagated noise', float(b),
              'critical gamma', float(b/a) if a else 'no overlap')
        if k == 1:
            ensure(a == 0 and b == 0, 'one step')
        if k == 2:
            ensure(a == Q(5, 2048) and b == Q(1, 64), 'two steps')
        if k == 3:
            ensure(b/Q(16, 3)-a == -Q(15, 131072), 'axis-tuned failure')
        if k == 4:
            ensure(b-a < 0, 'small gamma failure')
        for gamma in (1., 16/3, 8.):
            data = fourier(k, gamma)
            if k == 2 and gamma == 8.:
                ensure(max(abs(data[t+1]-float(lo[t])) for t in range(3)) < 1.e-14,
                       'two-step Fourier check')
            # Avoid subtracting two growing terms at high depth.
            if k <= 4:
                ensure(abs(data[1]-(tail(k, 1)+float(b)/gamma-float(a))) < 2.e-13,
                       'contact Fourier check')
            for t in range(2, 7):
                ensure(abs(data[t]-tail(k, t)) < 2.e-14, 'separated Fourier check')
            ensure(data[2]*data[4] >= data[3]**2-1.e-19, 'buffered Hankel')
            ensure(data[3] >= (2/pi)**4*exp(-3*pi)/(2*2**.5*pi), 'positive signal')
    print('All rational and Fourier checks passed.')


if __name__ == '__main__':
    main()
