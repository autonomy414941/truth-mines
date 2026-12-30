"""Checks for the two-copy coupling: finite tree constants, local submersion,
kernel normalization and a signed-error recurrence."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb, factorial, log
import numpy as np

D = range(4)


def check(test, cause):
    if not test:
        raise ArithmeticError(cause)


def mul(x, y):
    z = [0]*(len(x)+len(y)-1)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            z[i+j] += u*v
    return z


def mask_moments(a, n):
    # a symmetric 1D mask with integer coefficients, before normalization.
    w = mul(a, a)
    offset = len(a)-1
    return [sum((-1 if j % 2 else 1)*w[offset+j]*comb(2*k, k+j)*(1 if j == 0 else 2)
                for j in range(min(k, offset)+1)) for k in range(n+1)]


def independent_sum(x, y):
    return [sum(comb(k, i)*x[i]*y[k-i] for i in range(k+1)) for k in range(min(len(x), len(y)))]


def tree_bounds(n, order):
    # Let x=s/4. T_order(1-x/2) computed by the doubled recurrence.
    a, b = [2], [2, -1]
    for _ in range(2, order+1):
        c = mul([2, -1], b)
        for i, v in enumerate(a):
            c[i] -= v
        a, b = b, c
    cheb = [-v for v in b[1:]]
    check(b[0] == 2 and cheb[0] == order**2, 'Chebyshev scaling')
    rem = mul(cheb, mul(cheb, cheb))
    deg = len(rem)-1
    h = mul([1]*n, [1]*n)
    link = mul(h, [1]*n)
    X, Y = [mask_moments(m, deg) for m in (link, h)]
    plane, transverse = [independent_sum(m, m) for m in (X, Y)]
    # Weight the plane by s1+s2 before summing the four coordinates.
    moment = independent_sum(plane[1:], transverse)
    # The numerator polynomial is 1 - rem(s/4)/order**6.
    lower = Q(-sum(rem[j]*4**(deg-j)*moment[j-1] for j in range(1, deg+1)),
              n**16*order**6*4**deg)
    upper = lower+Q(3*22**2*n**4, 2*7**2*order**4)
    return lower, upper


def tree():
    intervals = []
    for n, noise in [(1, 0), (2, Q(4)), (4, Q(4321, 1024))]:
        lo, hi = tree_bounds(n, 64)
        if n == 1:
            check(lo <= Q(1, 2) <= hi, 'bare tree variance')
            continue
        u = noise/(Q(1, 2)-lo)
        v = noise/(Q(1, 2)-hi)
        intervals.append((u, v))
        print('stride, tree interval, matching gamma interval', n, float(lo), float(hi), float(u), float(v))
    check(intervals[0][0] > Q(99, 10) and intervals[1][1] < Q(98, 10), 'incompatible normalizations')


def mean_jacobian():
    # Enumerate both orderings explicitly. A_mu(y) = (-1)^y_(mu+1).
    table = [[Q(0) for _ in D] for _ in D]
    mean = [Q(0) for _ in D]
    count = 0
    for z in product((-1, 0, 1), repeat=4):
        orders = list(permutations(i for i in D if z[i]))
        w = Q(1, 2**(4+sum(map(abs, z)))*len(orders)**2)
        def connector(order):
            a = [0]*4
            for i in order:
                a[i] = z[i]*(-1 if a[(i+1) % 4] else 1)
            return a
        paths = [connector(o) for o in orders]
        for left, right in product(paths, repeat=2):
            count += 1
            for mu in D:
                x = [a-b for a, b in zip(left, right)]
                x[mu] += -2 if z[(mu+1) % 4] else 2
                for j in D:
                    table[mu][j] += w*sum(x)*x[j]
                mean[mu] += w*sum(x)
    correction = [[table[i][j]-4*int(i == j) for j in D] for i in D]
    check(count == 10473 and mean == [0]*4, 'mean check')
    check(all(a == correction[0] for a in correction) and sum(correction[0]) >= 0, 'common term')
    print('ordered pairs, radial common row, determinant',
          count, *correction[0], 4**3*(4+sum(correction[0])))
    # At the flat input every first-order real derivative vanishes.
    # For exactly straight decimation the radial derivative vanishes even
    # after subtracting its component along the tangent at every input.
    check(sum(Q(1, 2**(4+sum(map(abs, z)))) for z in product((-1, 0, 1), repeat=4)) == 1,
          'centered shift mass')


def two_copy():
    # Independent deterministic quadrature for the damped Gaussian cross test.
    x, w = np.polynomial.hermite.hermgauss(48)
    QW = np.outer(w, w)/np.pi
    t = .25
    for signal, noise in [(.5, 0.), (.097, .5), (.06, .54), (0., .54)]:
        a = np.sqrt(2*signal+noise)*x[:, None]
        b = np.sqrt(noise)*x[None, :]
        y, z = a+b, a-b
        g = np.exp(-t*(y*y+z*z))*QW
        value = 3*(g*y*z).sum()*g.sum()**2
        formula = 3*signal/((1+2*t*noise)*(1+2*t*(noise+2*signal)))**2.5
        check(abs(value-formula) < 2.e-12, 'damped Gaussian overlap')
        if signal == 0:
            check(noise > 0 and abs(value) < 1.e-14, 'positive single-copy floor with zero overlap')
    print('one-dimensional Hermite products checked')


def drift():
    c = 11/(3*np.pi**2)
    a, z = c*log(2), c*51/121
    B = lambda n: 20+a*n+z*log(n+2)
    for N in [40, 400, 4000]:
        K = N-10
        y, e, maximum = B(N), 0., 0.
        accumulated, total = 0., 0.
        for j in range(K):
            i = N-j
            err = (-1)**j*.04
            step = lambda u: u-a-a*z/u
            y = step(y)+err
            e += err
            maximum = max(maximum, e)
            accumulated += abs(B(i-1)-step(B(i)))
            total += a*z/B(i)**2
        bound = (maximum+accumulated)*np.exp(total)
        check(y-B(N-K) <= bound+1.e-10, 'signed prefix comparison')
        check(.04*K >= .04*(N-11), 'divergent absolute error budget')
        print('steps, signed maximum, absolute sum, Gronwall upper error', K, maximum, .04*K, bound)


def nonlinear_check():
    # A translation-periodic variation reduces the calculation to a fine
    # period two. The full output is still computed by the compact path code.
    from stencil import average, expq
    coords = np.indices((2,)*4)
    const = np.zeros((12,)+(2,)*4+(4, 3))
    alt = np.zeros((4,)+(2,)*4+(4, 3))
    for d in D:
        for color in range(3):
            const[3*d+color, ..., d, color] = 1
        alt[d, ..., d, 0] = 1-2*coords[(d+1) % 4]
    def fun(x):
        v = average(expq(x)).reshape(4, 4)
        return np.r_[v[:, 1:].ravel(), v[:, 0]]
    eps = .002
    h = 2.e-6
    x = eps*alt.sum(axis=0)
    full = np.stack([(fun(x+h*v)-fun(x-h*v))/(2*h) for v in np.concatenate((const, alt))], axis=1)
    full[12:] /= -eps
    target = np.zeros((16, 16))
    target[:12, :12] = np.eye(12)*2
    target[12:, 12:] = np.eye(4)*4+.5
    error = np.max(np.abs(full-target))
    check(error < .025, 'nonlinear Jacobian check')
    print('nonlinear Jacobian residual after radial scaling', error)
    # Reject a bounded Haar L2 inverse even at a single fixed precision.
    upper = lambda n: np.exp(8.)*8**n/factorial(n)
    check(upper(75) < 1.e-30, 'high-character suppression')
    print('spin 75/2, conditional norm upper bound at precision 8', upper(75))



if __name__ == '__main__':
    tree()
    mean_jacobian()
    nonlinear_check()
    two_copy()
    drift()
