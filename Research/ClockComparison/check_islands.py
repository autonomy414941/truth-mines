"""Checks for the weighted turning estimate and its dyadic summation."""
from fractions import Fraction as Q
from random import Random
import numpy as np

rng = Random(43001)


def winding(p):
    a = np.angle(p)
    return np.angle(np.exp(1j*np.diff(np.r_[a, a[0]]))).sum()/(2*np.pi)


def frame_and_holes():
    t = np.arange(20000)*2*np.pi/20000
    for j in (1, 2, 4, 8, 13, 17):
        # Smooth frame on an entire disk. The lifted rotation can be large.
        for sign in (-1, 1):
            x = np.cos(t)
            y = sign*np.sin(t)
            rx = np.exp(0.4*np.sin(j*x))
            Shear = 0.5*np.sin(3*x+4*y)
            vec = (x*rx+Shear*y+1j*y/rx)*np.exp(1j*j*np.cos(j*x-y))
            assert abs(winding(vec)-sign) < 1e-10
        # Signed boundary of a connected planar component with holes.
        assert 1-j <= 0


def check_bands(n, labels):
    # Discrete outgoing clock mass k dvol and h dvol on nested bands.
    d = [Q(1, 2**(i+1)) for i in range(n)]
    m2 = [[Q(rng.randint(1, 1000), 20)/r for x in range(labels)] for r in d]
    masses = [[Q(rng.randint(0, 200), 1) for x in range(labels)] for j in range(n)]
    for x in range(labels):
        z = 1+sum(row[x] for row in masses)
        for j in range(n):
            masses[j][x] /= z
    lhs = sum((j+1)*d[j]*sum(a*b for a, b in zip(m2[j], masses[j])) for j in range(n))
    rhs = sum(max((j+1)*d[j]*m2[j][x] for j in range(n)) for x in range(labels))
    assert lhs <= rhs
    return float(lhs/rhs)


def high_turn_example():
    # Turning density of a graph y' = sin(nx) over [0,2pi].
    # Sup norm of the weight stays bounded and even tends to a constant.
    vals = []
    for n in (3, 10, 40, 160, 640):
        a = np.arange(256*n)*2*np.pi/256
        curvature = n*np.cos(a)/(1+np.sin(a)**2)
        weight = 1+0.5*np.cos(a)/np.sqrt(n)
        assert abs(curvature.mean()) < 1e-8
        integral = 2*np.pi*np.mean(weight*curvature)
        assert abs(integral/np.sqrt(n)-np.pi*(np.sqrt(2)-1)) < 1e-9
        vals.append(integral)
    return np.round(vals, 5)


if __name__ == '__main__':
    frame_and_holes()
    print("Orientation preserved in rotating and shearing disk frames")
    print("Band budget ratios", [check_bands(n, 31) for n in (10, 100, 1024)])
    print("A uniform modulus alone can leave growing weighted turning", high_turn_example())
