"""Pythagorean equal-distance clover tests for the centered Maxwell limit.

The first part uses exact rational Taylor coefficients and a Cauchy bound.
The last part uses independent real-space quadrature and is diagnostic only.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod

AXES = range(4)
PLANES = list(combinations(AXES, 2))
PAIRS = [(I, J) for I, J in combinations_with_replacement(PLANES, 2) if set(I) & set(J)]
VECS = [(5, 0, 0, 0), (3, 4, 0, 0), (1, 2, 2, 4)]
EXPECTED = [Q(21248, 3), Q(3491902208, 1171875), Q(-924675328, 1171875)]


def require(test, cause):
    if not test:
        raise ArithmeticError(cause)


def convolution(x, y):
    z = [Q(0)]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i+j] += a*b
    return z


@lru_cache(None)
def moments(m, K):
    # Even moments divided by (2j)! from four uniforms of half-width 1/2
    # and m additional uniforms of half-width one.
    y = [Q(1)]
    for i in range(4+m):
        w = Q(1, 2) if i < 4 else Q(1)
        y = convolution(y, [w**(2*j)/factorial(2*j+1) for j in range(K+1)])[:K+1]
    return y


def pairs(I, J):
    a, b = I
    c, d = J
    return [(i, j, -e*f) for i, r, e in [(a, b, 1), (b, a, -1)]
            for j, t, f in [(c, d, 1), (d, c, -1)] if r == t]


@lru_cache(None)
def indices(k):
    return [tuple(u.count(i) for i in AXES) for u in combinations_with_replacement(AXES, k)]


def coefficients(v, K):
    require(sum(z*z for z in v) == 25, 'unit direction')
    @lru_cache(None)
    def G(alpha):
        # 5^|alpha| times the unnormalized derivative of |x|^-2 at x=v/5.
        if sum(alpha) == 0:
            return 1
        s = 0
        for i, n in enumerate(alpha):
            if n:
                a = list(alpha)
                a[i] -= 1
                s += 2*n*v[i]*G(tuple(a))
                if n >= 2:
                    a[i] -= 1
                    s += 25*n*(n-1)*G(tuple(a))
        return -s

    def M(I, J, beta):
        s = 0
        for i, j, sign in pairs(I, J):
            idx = [2*n for n in beta]
            idx[i] += 1
            idx[j] += 1
            s += sign*G(tuple(idx))
        return Q(s, 5**(sum(beta)*2+2))

    entries = {}
    for I, J in PAIRS:
        y = [moments((I+J).count(i), K) for i in AXES]
        entries[I, J] = [sum(M(I, J, a)*prod(y[i][a[i]] for i in AXES)
                             for a in indices(j)) for j in range(K+1)]
    return entries


def exact():
    r = 50
    K = 10
    # Bound a Taylor tail for each matrix entry on the circle |t|=1/14.
    e = 2368*Q(14, r)**(2*K+2)/(1-Q(14, r)**2)
    results = []
    for i, v in enumerate(VECS):
        entries = coefficients(v, K if i < 2 else 2)
        c = [sum((1 if I == J else 2)*convolution(y, y)[j] for (I, J), y in entries.items())
             for j in range(3)]
        require(c == [96, 0, EXPECTED[i]], 'clover angular coefficients')
        print('direction, leading, second, fourth', v, *c)
        if i < 2:
            vals = {(I, J): sum(z*Q(1, r)**(2*j) for j, z in enumerate(y))
                    for (I, J), y in entries.items()}
            val = sum((1 if I == J else 2)*z*z for (I, J), z in vals.items())
            bound = sum((1 if I == J else 2)*(2*abs(z)+e)*e for (I, J), z in vals.items())
            results.append((val, bound))
            print('scaled covariance, absolute error bound at r=50', float(val), float(bound))
    (a, ea), (b, eb) = results
    require(Q(6, 10000) < a-b-ea-eb and a-b+ea+eb < Q(7, 10000), 'finite defect')
    print('difference bounds', float(a-b-ea-eb), float(a-b+ea+eb))
    return [float(z[0]) for z in results]


def repair():
    # Real Laplace variables, so 4 sin^2(q_i/2) becomes 2-2 cosh(p_i).
    # Compose the moment series with the proposed finite filter termwise.
    one = (0,)*4
    add = lambda x, y: tuple(a+b for a, b in zip(x, y))
    unit = lambda i: tuple(int(j == i) for j in AXES)
    def mul(x, y):
        z = {}
        for a, u in x.items():
            for b, v in y.items():
                if sum(add(a, b)) <= 2:
                    z[add(a, b)] = z.get(add(a, b), 0)+u*v
        return z
    for I in PLANES:
        J = {one: Q(1)}
        for i in I:
            J[unit(i)] = -Q(1, 6)
            J[add(unit(i), unit(i))] = -Q(1, 72)+Q(7, 360)
        for i, j in product(I, repeat=2):
            a = add(unit(i), unit(j))
            J[a] = J.get(a, 0)+Q(1, 72)
        for i in AXES:
            a = add(unit(i), unit(i))
            J[a] = J.get(a, 0)+Q(1, 1440)
        for i in AXES:
            for w in [Q(1, 2), Q(1, 2)]+([Q(1)] if i in I else []):
                J = mul(J, {one: 1, unit(i): w*w/6, add(unit(i), unit(i)): w**4/120})
        for degree in range(3):
            for a in indices(degree):
                require(J[a] == Q(1, 12**degree*prod(factorial(n) for n in a)), 'isotropic inverse')
    print('fourth-order filter verified on all six planes')


def integral(v):
    import numpy as np
    # Independent quadrature. 1/|x|^2 = integral_0^infty exp(-s |x|^2) ds.
    # Each coordinate has a piecewise polynomial convolution density.
    t, tw = np.polynomial.legendre.leggauss(120)
    t, tw = 50*(t+1), 50*tw
    u, uw = np.polynomial.legendre.leggauss(14)
    @lru_cache(None)
    def factor(m, x, order):
        y = np.concatenate([k+.5*(u+1) for k in range(-2-m, 2+m)])
        w = np.tile(.5*uw, 4+2*m)
        g = sum((-1)**(a+b)*comb(4, a)*comb(m, b)*np.maximum(y+2+m-a-2*b, 0.)**(3+m)
                for a in range(5) for b in range(m+1))/(2**m*factorial(3+m))
        require(abs((g*w).sum()-1) < 1.e-11, 'density normalization')
        z = (x/5+y[None, :]/50)
        t0 = t[:, None]
        d = [1, -2*t0*z, 4*t0*t0*z*z-2*t0][order]
        return (np.exp(-t0*z*z)*d*g*w).sum(axis=1)
    result = 0.
    for I, J in PAIRS:
        C = sum(sign*np.dot(tw, prod(factor((I+J).count(k), v[k], (i, j).count(k))
                                     for k in AXES)) for i, j, sign in pairs(I, J))
        result += (1 if I == J else 2)*C*C
    return float(result)


if __name__ == '__main__':
    repair()
    result = exact()
    for v, scaled in zip(VECS, result):
        independent = integral(v)
        print('quadrature', v, independent)
        require(abs(independent-scaled) < 1.e-7, 'independent real-space quadrature')
