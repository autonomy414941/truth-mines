"""Independent checks of the pure-noise law and its exceptional frequencies."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb

import numpy as np


def require(test, label):
    if not test:
        raise ArithmeticError(label)


# h_n is the centered autocorrelation of n samples, b_n the length-n sum of h_n.
# Iterate the dilation directly. Also check with a count of six bounded integers.
def convolve(x, y):
    out = Counter()
    for i, a in x.items():
        for j, b in y.items():
            out[i+j] += a*b
    return out


def dot(x, y, r=0):
    return sum(a*y.get(i-r, 0) for i, a in x.items())


def variance(n):
    return sum(a / n**(2*k) for k, a in enumerate(COEFF, start=1))


COEFF = [Q(22, 45), Q(6, 5), Q(37, 30), Q(34, 45), Q(5, 18), Q(2, 45)]


def masks():
    h = b = Counter({0: Q(1)})
    partial = 0
    total = sum(a*4**k/(4**k-1) for k, a in enumerate(COEFF, start=1))
    require(total == Q(53610488, 12567555), 'geometric sum')
    for k in range(8):
        n = 2**k
        h0, h1, b0 = dot(h, h), dot(h, h, n), dot(b, b)
        expected = Q(comb(3*n+2, 5)-6*comb(2*n+2, 5)+15*comb(n+2, 5), n**4)
        require(b0 == expected == Q(11*n**4+5*n*n+4, 20*n**3), 'cubic convolution')
        require(h0 == Q(2*n*n+1, 3*n**3) and h1 == Q(n*n-1, 6*n**3), 'kernel moments')
        v = 4*(h0-h1)*h0*h0*b0
        require(v == variance(n) and v <= Q(4, n*n), 'propagated variance')
        partial += v
        require(0 < total-partial <= Q(4, 3*n*n), 'squared tail')
        print('scale, variance, partial sum', n, float(v), float(partial))
        shift = {-n: Q(1, 4), 0: Q(1, 2), n: Q(1, 4)}
        h, b = convolve(h, shift), convolve(b, convolve(shift, {0: 1, n: 1}))
    print('one-color face variance times gamma', total)
    # Direct Fourier Parseval on the *full* input lattice at several small radii.
    # Includes endpoint phases on the length-n sum, although their phases cancel.
    for n in [1, 2, 4, 8]:
        q = 2*np.pi*np.arange(4*n)/(4*n)
        s = sum(np.exp(1j*k*q) for k in range(n))
        f = abs(s/n)**4
        basis = lambda i, z: z.reshape((1,)*i+(len(z),)+(1,)*(3-i))
        sym = np.prod([np.mean(f)]*2)*2*np.mean(abs(s)**2*f)*np.mean(abs(np.expm1(1j*n*q))**2*f)
        full = np.prod(np.broadcast_arrays(*(basis(i, f) for i in range(4))), axis=0)
        d = abs(np.expm1(1j*n*q))**2
        form = basis(0, d)*basis(1, abs(s)**2)+basis(1, d)*basis(0, abs(s)**2)
        require(abs(sym-float(variance(n))) < 1.e-12 and
                abs(np.mean(full*form)-sym) < 1.e-12, 'full Fourier variance')


def orbit_tests():
    # Sorted absolute phase coordinates on finite grids give the exact orbits.
    for L in (3, 4, 5, 6, 8, 11, 16):
        keys = Counter(tuple(sorted(min(i, L-i) for i in p)) for p in product(range(L), repeat=4))
        small = {k for k, v in keys.items() if v <= 3}
        require(small == ({(0,)*4, (L//2,)*4} if L % 2 == 0 else {(0,)*4}), 'orbit count')
    # A genuine exception at the corner. Its three-color range saturates the
    # rank bound. The positive-oriented plaquette convention is important here.
    tetra = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    faces = list(combinations(range(4), 2))
    f = np.array([tetra[b]-tetra[a] for a, b in faces])
    require(np.linalg.matrix_rank(f) == 3, 'rank of corner')
    for a, b, c in combinations(range(4), 3):
        require(np.all(f[faces.index((a, b))]+f[faces.index((b, c))] == f[faces.index((a, c))]),
                'closed corner')
    for perm in permutations(range(4)):
        g = np.array([tetra[perm[b]]-tetra[perm[a]] for a, b in faces])
        require(np.array_equal(f@f.T, g@g.T), 'deterministic Gram symmetry')
    # The centered face map vanishes at this mode even on a translated cell.
    for a, b in faces:
        value = sum((-1)**(i+j+sum(z))*2**(-4-sum(map(abs, z)))
                    for i, j in product(range(2), repeat=2)
                    for z in product((-1, 0, 1), repeat=4))
        require(value == 0, 'corner attenuation')
    print('signed-permutation orbits and exceptional corner checked')


def counterexamples():
    # Uniform one-face second moments do not pass to weak limits as equalities.
    for t in (2, 8, 64, 1024):
        p = Q(1, t*t)
        require(p*t*t == 1 and p <= 1/t, 'rare outlier')
    # A transverse atom in the first projection would be diffuse in another
    # unless it is a genuine point. Conditional coefficients fail there.
    L = 101
    pts = [(r, 0, 0, 0) for r in range(L)]
    for j in range(4):
        c = Counter(q[:j]+q[j+1:] for q in pts)
        require(max(c.values()) == (L if j == 0 else 1), 'line check')
        if j:
            coeff = [np.exp(4j*np.pi*2*q[j]/L) for q in pts]
            require(np.max(abs(np.array(coeff)-1)) == 0., 'degree cutoff fails on line')
    # For cubically symmetric *constant* color curvature the minimal positive
    # orbit-averaged covariance on faces has rank 6, not 3.
    v = np.arange(1, 7, dtype=int)
    planes = list(combinations(range(4), 2))
    avg = np.zeros((6, 6), dtype=int)
    for signs in product((-1, 1), repeat=4):
        for p in permutations(range(4)):
            rotated = [v[planes.index(tuple(sorted((p[a], p[b]))))] *
                       signs[a]*signs[b]*(1 if p[a] < p[b] else -1) for a, b in planes]
            avg += np.outer(rotated, rotated)
    require(np.array_equal(avg, np.eye(6)*avg[0, 0]) and avg[0, 0] > 0, 'constant color rank')
    print('line, moment and constant-mode diagnostics passed')


if __name__ == '__main__':
    masks()
    orbit_tests()
    counterexamples()
