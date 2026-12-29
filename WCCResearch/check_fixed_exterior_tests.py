"""Coordinate relabeling, Schwarzschild meet and affine parameter checks.

No statement about full nonlinear evolution of the interior is tested.
"""
from fractions import Fraction as F
import math
import random


def require(value, name):
    if not value:
        raise AssertionError(name)


def coordinates():
    # phi(y)=Ly. In covariant components both tensors are multiplied by
    # L^2. Unit spatial normals become L^-1 times the old components.
    rng = random.Random(391)
    n = 0
    for L in [1, 2, 11, 101, 2**70]:
        for _ in range(101):
            lengths = [rng.randint(1, 100) for i in range(3)]
            g = [a**2 for a in lengths]
            k = [rng.randint(-99, 99) for i in range(3)]
            h = [L*L*i for i in g]
            p = [L*L*i for i in k]
            # Each component of the shape operator remains unchanged.
            require(all(F(a,b) == F(c,d) for a,b,c,d in zip(k,g,p,h)), 'second form')
            require(all(F(i,L*L) == j for i,j in zip(h,g)), 'inverse metric pullback')
            a = rng.randrange(3)
            old = F(1,lengths[a])
            new = old/L
            require(g[a]*old**2 == h[a]*new**2 == 1, 'spatial normal')
            # A Minkowski ray x=t in the old frame becomes y=t/L.
            b = F(71,3)
            require((b/L)/F(1,L) == b, 'coordinate radius cannot scale affine length')
            if L > 1:
                require(b/L != b, 'negative control')
            n += 1
    print('PASS ', n, 'coordinate changes and normalizations')


def tortoise(x):
    return x+16*math.log((x-16)/16)


def measure(rb, outer):
    lo, hi = rb, outer
    target = (tortoise(rb)+tortoise(outer))/2
    for _ in range(100):
        m = (lo+hi)/2
        if tortoise(m) < target:
            lo = m
        else:
            hi = m
    meet = (lo+hi)/2
    require(rb < meet < outer, 'meeting outside right reference')
    a = tortoise(meet)-tortoise(rb)
    b = tortoise(outer)-tortoise(meet)
    require(a > 0 and abs(a-b) <= 1e-12*outer, 'equal lab times')
    energy = math.sqrt(1-16/outer)
    length = (meet-rb)/energy
    require(math.isclose(meet-length*energy,rb,abs_tol=1e-14*outer),
            'unit normal affine parameter')
    return length


def schwarzschild():
    # The throat is strictly inside the assigned part of the data.
    for r in range(3,100):
        area = r*(1+F(4,r))**2
        dr = 1-F(16,r*r)
        require(1-F(16,area) == F(r-4,r+4)**2, 'isotropic to areal')
        require((r > 4) == (dr > 0) and (r == 4) == (dr == 0), 'throat')
    n = 0
    for b in [16.01, 17, 23, 61, 107, 222]:
        last = 0
        for i in range(1,160):
            outer = b*2**(i/8)
            s = measure(b, outer)
            require(s > last, 'increasing post-crossing length in sample')
            if i > 120:
                require(0.49 < s/outer < 0.51, 'large sphere asymptotics')
            last = s
            n += 1
    print('PASS ', n, 'Schwarzschild radial meet and post-crossing length checks')


if __name__ == '__main__':
    coordinates()
    schwarzschild()
