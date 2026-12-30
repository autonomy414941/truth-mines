"""Stress tests for dyadic action estimates, with exact checks of the masks."""
from fractions import Fraction as Q
from itertools import product
from math import asinh, log, pi, sin, sqrt
from collections import defaultdict

import numpy as np

from stencil import ONE, check, unit, expq, energy, average, noise_cost


def mask():
    # One oriented face. The other five use permutations.
    a = defaultdict(Q)
    for z in product((-1, 0, 1), repeat=4):
        for i, j in product(range(2), repeat=2):
            x = (z[0]+i, z[1]+j, z[2], z[3])
            a[x] += Q(1, 2**(4+sum(map(abs, z))))
    columns = defaultdict(Q)
    for x, w in a.items():
        columns[tuple(i % 2 for i in x)] += w
    check(sum(a.values()) == 4 and set(columns.values()) == {Q(1, 4)}, 'balance')
    overlaps = []
    for axis in range(4):
        overlaps.append(sum(min(w, a.get(tuple(i+2*(j == axis) for j, i in enumerate(x)), Q()))
                            for x, w in a.items()))
    check(min(overlaps) > 0, 'neighbor overlap')
    print('row, columns, overlap, minimum nonzero weight', sum(a.values()),
          set(columns.values()), overlaps, min(a.values()))
    # Uniform saturation is an exact extremum of quadratic Jensen.
    # The cubic correction supplies slack even there.
    for x in (Q(1, 500), Q(1, 1000), Q(1, 2000)):
        psi = lambda y: y*y - 10*y**3
        check(16*psi(x)-psi(4*x) == 48*10*x**3, 'cubic check')
    # Failure of treating link noise as a positive source with the same scaling.
    # In this scalar test, equal l2-norm constant errors add coherently.
    for k in (1, 8, 64):
        print('scalar replacement, depth and ratio', k, Q(k*k, k))


def lift():
    # A smooth periodic Cartan connection A_2(x) = eps*cos(2 pi x_1 / L).
    # Sample exact holonomies. The normalized centered kernel has order h^3
    # link error, whereas an uncentered term can leave order h^2.
    # Use translational invariance in three coordinates to reduce the arrays.
    def sampled(h, repeats=2):
        n = round(4/h)
        u = np.broadcast_to(ONE, (repeats,n,repeats,repeats,4,4)).copy()
        y = np.arange(n)[None, :, None, None] * h
        u[..., 2, :] = expq(.16*h*np.cos(pi/2*y)[..., None]*np.array([0., 1., 0.]))
        return u
    v = sampled(1., 1)
    data = []
    for n in (2, 4, 8):
        u = sampled(1./n)
        m = average(u)
        err = np.max(np.linalg.norm(unit(m)-v, axis=-1))
        copies = (2*n)**3
        data.append((n, copies*energy(u), err, copies*noise_cost(m, v)))
        v = sampled(1./n, 1)
    for n, action, err, cost in data:
        print('Cartan lift, subdivision, fine S, max link error, total noise',
              n, float(action), float(err), cost)
    check(data[-1][2] < data[0][2]/35 and data[-1][3] < data[0][3]/8, 'smooth order')
    check(max(t[1] for t in data) < 1.3*data[0][1], 'fine action')


def weights():
    # One-axis inverse stiffness, divided by the Wilson dispersion.
    # beta_0 at the microscopic end, B fixed at the terminal end.
    B = 10.
    c, d = 11/(3*pi**2), 51/121
    for k in (1, 4, 16, 64, 256, 1024, 4096):
        b = [B]
        for _ in range(k):
            b.append(b[-1]+c*log(2)*(1+d*c/b[-1]))
        q = 2*pi/(8*2**((k-1).bit_length()))
        x = 4*sin(q/2)**2
        a = t = 0.
        for n in reversed(range(k)):
            t = t/16-a/32
            a = a/4-3/(16*b[k])+1/(8*b[n])
        inverse = 1/b[k]+x*(a+t*x)
        # On a single terminal-scale Fourier mode the exact low-frequency
        # slope starts at the bare beta, even though late noise costs only B.
        print('depth, beta_uv/B, stiffness/B', k, b[k]/B, 1/(B*inverse))
        if k >= 16:
            check(abs(inverse*b[k]-1) < .001, 'low mode has bare stiffness')
        if k >= 64:
            root = -2/b[k]/(a+sqrt(a*a-4*t/b[k]))
            width = 2*asinh(sqrt(-root)/2)
            check(abs(1/b[k]+root*(a+root*t)) < 2.e-15, 'pole location')
            print('strip ceiling, scaled ceiling', width, width*sqrt(b[k]*a))
    # Check the inverse kernel by directly summing all temporal images.
    for k in (1, 2, 4, 7):
        m = 2**k
        q = .78
        x = 4*sin(q/2)**2
        b = [10.+j for j in range(k+1)]
        def avg(n, fine):
            r = 0.
            for j in range(n):
                p = (q+2*pi*j)/n
                w = (sin(q/2)/(n*sin(p/2)))**4
                r += w / (4*sin(p/2)**2 if fine else 1.)
            return r / (n*n)
        direct = avg(m, True)/b[k] + sum(avg(2**j, False)/(8*b[j]) for j in range(k))
        a = t = 0.
        for n in reversed(range(k)):
            t = t/16-a/32
            a = a/4-3/(16*b[k])+1/(8*b[n])
        check(abs(direct-(1/(x*b[k])+a+t*x)) < 1.e-13, 'alias recursion')


if __name__ == '__main__':
    mask()
    weights()
    lift()
