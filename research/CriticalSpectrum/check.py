"""Symbolic and exact finite tests for the radial spectral condition."""
from fractions import Fraction as F
from math import isqrt
from random import Random

import sympy as sp


def require(statement, name):
    if not statement:
        raise ArithmeticError(name)


def speed():
    d, y, h = sp.symbols('d y h', commutative=False)
    # Keep the radial derivative noncommuting with the speed term.
    base = -(d+y)**2 + y**2
    change = -(d+y+h)**2 + (y+h)**2 - base
    require((change + d*h + h*d).expand() == 0, 'noncommuting squares')
    # After removal of the constant frequency n, D -> D - i*n.
    a, k = sp.symbols('a k')
    u = sp.Function('u')(a)
    z = sp.exp(a)
    delta = -sp.I*((z*u).diff(a) + z*u.diff(a)) - 2*k*z*u
    w = sp.exp(-sp.I*k*a)*u
    direct = -sp.I*((z*w).diff(a) + z*w.diff(a))*sp.exp(sp.I*k*a)
    require((direct - delta).simplify() == 0, 'frequency sign')
    print('noncommuting squares and speed sign passed')


def caccioppoli():
    s = sp.symbols('s', real=True)
    u, l, z, y = (sp.Function(name, real=True)(s) for name in 'ulzy')
    # For real scalar u the radial square contributes y^2 in real part.
    p = -u.diff(s, 2) + y**2*u + 2*l*u.diff(s) + l.diff(s)*u - l**2*u
    left = p*z**2*u
    right = (z*u).diff(s)**2 + (y**2-l**2)*z**2*u**2 \
        - z.diff(s)**2*u**2 - 2*l*z*z.diff(s)*u**2
    flux = l*z**2*u**2 - u.diff(s)*z**2*u
    require((left - right - flux.diff(s)).expand() == 0, 'local pairing')
    print('local pairing with boundary derivative passed')


def smoothing():
    t, e = sp.symbols('t e', real=True, positive=True)
    w = sp.sqrt(t**2+e)
    q = (w+t)**4/16
    require(sp.simplify(q*(w-t)**4 - e**4/16) == 0, 'inverse step')
    # These scaled logarithmic derivative expressions stay bounded
    # because |t/w| <= 1.
    for i, expected in enumerate([1, 4, 16-4*t/w,
                                   60-48*t/w+12*(t/w)**2]):
        require(sp.simplify(q.diff(t, i)*w**i/q-expected) == 0,
                f'step derivative {i}')
    print('step identity and derivatives through order three passed')


def clipping():
    rng = Random(291)
    delta, large, L = F(1, 4), 512, 8
    nu = delta/(4*large)
    for i in range(8192):
        # Use the increasing concave proxy c*u/(c+u) on the
        # square root u, testing only the order inequalities.
        c = F(2)**rng.randrange(-40, 41)
        x = F(2)**rng.randrange(-40, 81)
        h = lambda u: c*u/(c+u)
        clip = lambda u: max(delta*h(x), min(L*h(u), large*h(x)))
        a = rng.randrange(0, 10000)
        b = rng.randrange(0, 10000)
        # An exact upper approximation to sqrt(a^2+b^2)
        # is unnecessary since the half-increment bound suffices.
        a, b = max(a, b), min(a, b)
        r = a+F(b, 2)
        require(a*a+b*b <= r*r, 'increment')
        require(clip(r) <= (1-nu)*(clip(a)+clip(b)), 'margin')
        if L*h(a) >= large*h(x):
            require(a >= x*large/L, 'high')
        if L*h(a) <= delta*h(x):
            require(a <= x*delta/L, 'low')
    # The wrong cap can put a high slope in the spectral interval.
    x = 2**50
    c = 8
    require(L*x > large*c and delta*c < L*c < large*c,
            'unmatched cap at y=1')
    print('8192 clipped pairs and the mismatched-cap regression passed')


def lattice():
    # For the string use 0 < 3p^2-4q^2 <= 48 as a fixed product
    # window. Sample on both sides of every dyadic boundary.
    counts = {}
    for p in range(1, 2**17):
        a = isqrt(max(0, 3*p*p-49))//2
        b = isqrt(3*p*p-1)//2
        for q in range(a, b+1):
            gap = 3*p*p - 4*q*q
            if gap > 48:
                continue
            require(3 <= gap <= 48, 'residue lower bound')
            h = p.bit_length()-1
            counts[h] = counts.get(h, 0)+1
    require(len(counts) >= 15 and max(counts.values()) < 16, 'block count')
    print('string positive-p counts including q=0', counts)


if __name__ == '__main__':
    speed()
    caccioppoli()
    smoothing()
    clipping()
    lattice()
