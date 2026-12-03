"""Floating point check on the unit ball of R^n. Not part of the proof.

For the first eigenfunction of the ball it computes the integrals of the proof, tests the equation
with the function |x|^2 u, and prints the chain

    ratio of the ball  <=  Rayleigh quotient of the functions x_i u, divided by lambda_1  <=  bound.

usage: python3 ball_check.py [LARGEST_DIMENSION]        (needs numpy and scipy)
"""
import sys

import numpy as np
from scipy import special
from scipy.optimize import brentq

import ratio_bounds as rb


def first_zero(function, start, step=0.05):
    x = start
    while function(x) * function(x + step) > 0:
        x += step
    return brentq(function, x, x + step, xtol=1e-14)


def wavenumbers(kind, n):
    """(k, k') with lambda_1 = k^2, lambda_2 = k'^2 (buckling) or k^4, k'^4 (plate) on the unit ball."""
    nu = n / 2 - 1
    if kind == 'buckling':
        return tuple(first_zero(lambda x, o=o: special.jv(o, x), o + 0.5) for o in (nu + 1, nu + 2))

    def clamped(order):
        return lambda x: special.jv(order, x) * special.iv(order + 1, x) + special.iv(order, x) * special.jv(order + 1, x)
    return tuple(first_zero(clamped(o), o + 1.0) for o in (nu, nu + 1))


def ball_ratio(kind, n):
    k, k2 = wavenumbers(kind, n)
    return (k2 / k) ** (2 if kind == 'buckling' else 4)


def first_eigenvalue(kind, n):
    return wavenumbers(kind, n)[0] ** (2 if kind == 'buckling' else 4)


def profile(kind, n, r):
    """u, du/dr and the Laplacian of the radial first eigenfunction at the radii r."""
    nu = n / 2 - 1
    k = wavenumbers(kind, n)[0]
    bessel = lambda order: special.jv(order, k * r) / r ** nu
    modified = lambda order: special.iv(order, k * r) / r ** nu
    if kind == 'buckling':
        return bessel(nu) - special.jv(nu, k), -k * bessel(nu + 1), -k * k * bessel(nu)
    c = -special.jv(nu, k) / special.iv(nu, k)
    return (bessel(nu) + c * modified(nu), k * (-bessel(nu + 1) + c * modified(nu + 1)),
            k * k * (-bessel(nu) + c * modified(nu)))


def check(kind, n, nodes=400):
    """The numbers of the chain for one problem and one dimension."""
    x, w = np.polynomial.legendre.leggauss(nodes)
    r, w = 0.5 * (x + 1), 0.5 * w
    u, du, lap = profile(kind, n, r)
    integral = lambda f: float(np.sum(w * r ** (n - 1) * f))
    M, G, L = integral(u * u), integral(du * du), integral(lap * lap)
    S, T, A = integral(r * r * u * u), integral(r * r * du * du), integral(r * r * lap * lap)
    if kind == 'buckling':
        eigenvalue, weight = L / G, T
        residual = A - 4 * G - eigenvalue * (T - n * M)
        bound = 1 + float(rb.buckling_excess_enclosure(n)[1])
    else:
        eigenvalue, weight = L / M, S
        residual = A - 4 * G - eigenvalue * S
        bound = float(rb.plate_bound(n, rb.plate_best_constant(n)))
    return {'ball': ball_ratio(kind, n), 'quotient': (A + 2 * n * G) / weight / eigenvalue, 'bound': bound,
            'eigenvalue_error': abs(eigenvalue / first_eigenvalue(kind, n) - 1), 'equation_error': abs(residual) / A}


def main(argv):
    largest = int(argv[1]) if len(argv) > 1 else 10
    ok = True
    for kind in ('buckling', 'plate'):
        print('%s:   n | ball     | x_i u    | bound    | error of lambda_1 | error of the equation' % kind)
        for n in range(2, largest + 1):
            c = check(kind, n)
            good = (c['ball'] <= c['quotient'] <= c['bound'] and c['eigenvalue_error'] < 1e-9
                    and c['equation_error'] < 1e-9)
            ok = ok and good
            print('%s: %3d | %.6f | %.6f | %.6f | %.1e | %.1e%s' % (
                kind, n, c['ball'], c['quotient'], c['bound'], c['eigenvalue_error'], c['equation_error'],
                '' if good else '  FAILED'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
