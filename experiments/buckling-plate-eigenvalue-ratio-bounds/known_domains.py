"""Floating point sanity check on the disk.  Needs numpy and scipy.  Not part of the proof.

For each problem: the first eigenfunction of the disk, dilated so that lambda_1 = lam1, must
satisfy every equality of ratio_system.Model up to rounding, and its Gram matrix must be positive
semidefinite.  Its Rayleigh-Ritz matrix must be positive semidefinite at t = lambda_2/lambda_1 of
the disk, and must not be at the bound t of the certificates: there the system has no solution.

usage: python3 known_domains.py [certificates.json.gz]
"""
import sys
from fractions import Fraction as Fr

import numpy as np
from scipy import special as sp
from scipy.optimize import brentq

from moment_forms import ONE
from ratio_system import Model

LAM1 = {'buckling': Fr(15), 'plate': Fr(100)}


def plate_wavenumber(m):
    """The first k > 0 with a nonzero clamped solution J_m(k r) - c I_m(k r) on the unit disk."""
    g = lambda k: sp.jv(m, k) * sp.ivp(m, k) - sp.iv(m, k) * sp.jvp(m, k)
    lo = {0: 3.0, 1: 4.4}[m]
    return brentq(g, lo, lo + 0.5, xtol=1e-14)


def unit_disk(kind):
    """(radial profile with h = F'/r and q = h'/r, lambda_1, lambda_2/lambda_1) of the unit disk."""
    if kind == 'buckling':
        k = sp.jn_zeros(1, 1)[0]
        F = lambda r: sp.jv(0, k * r) - sp.jv(0, k)
        h = lambda r: -k * sp.jv(1, k * r) / r
        q = lambda r: k * k * sp.jv(2, k * r) / r ** 2
        return (F, h, q), k * k, (sp.jn_zeros(2, 1)[0] / k) ** 2
    k = plate_wavenumber(0)
    c = sp.jv(0, k) / sp.iv(0, k)
    F = lambda r: sp.jv(0, k * r) - c * sp.iv(0, k * r)
    h = lambda r: (-k * sp.jv(1, k * r) - c * k * sp.iv(1, k * r)) / r
    q = lambda r: (k * k * sp.jv(2, k * r) - c * k * k * sp.iv(2, k * r)) / r ** 2
    return (F, h, q), k ** 4, (plate_wavenumber(1) / k) ** 4


def disk_moments(kind, model, shift=(0.0, 0.0)):
    """Moments of the first eigenfunction of the disk with lambda_1 = model.lam1, b(u, u) = 1,
    in coordinates whose origin is `shift` away from the centre."""
    (F, h, q), lam_unit, ratio = unit_disk(kind)
    R = (lam_unit / float(model.lam1)) ** (0.5 if kind == 'buckling' else 0.25)
    nodes, weights = np.polynomial.legendre.leggauss(80)
    r = 0.5 * (nodes + 1)
    theta = 2 * np.pi * (np.arange(96) + 0.5) / 96
    rr, tt = np.meshgrid(r, theta, indexing='ij')
    w = (0.5 * weights * r)[:, None] * (2 * np.pi / 96) * np.ones_like(tt) * R * R
    x, y = rr * np.cos(tt), rr * np.sin(tt)
    hh, qq = h(rr), q(rr)
    d = {(0, 0): F(rr), (1, 0): hh * x / R, (0, 1): hh * y / R, (2, 0): (hh + qq * x * x) / R ** 2,
         (1, 1): qq * x * y / R ** 2, (0, 2): (hh + qq * y * y) / R ** 2}
    norm = np.sum(w * (d[1, 0] ** 2 + d[0, 1] ** 2)) if kind == 'buckling' else np.sum(w * d[0, 0] ** 2)
    xs, ys = R * x - shift[0], R * y - shift[1]
    keys = {k for f in model.eq for k in f} | set(model.keys)
    mom = {k: float(np.sum(w * xs ** k[0][0] * ys ** k[0][1] * d[k[1]] * d[k[2]]) / norm) for k in keys if k != ONE}
    mom[ONE] = 1.0
    return mom, ratio


def value(form, mom):
    return sum(float(c) * mom[k] for k, c in form.items())


def report(kind, bound):
    """`bound` is the value of t at which the Rayleigh-Ritz matrix is also evaluated."""
    model = Model(kind, LAM1[kind], 2)
    mom, ratio = disk_moments(kind, model, shift=(0.3, -0.2))
    gauge_rows = len(model.eq) - 4
    worst = max(abs(value(f, mom)) for f in model.eq[:gauge_rows])
    mom, ratio = disk_moments(kind, model)
    centred = max(abs(value(f, mom)) for f in model.eq)
    kappa = value(model.kappa, mom)
    gram = np.array([[value(f, mom) for f in row] for row in model.gram])
    lo, hi = Fr(kappa).limit_denominator(1000) - Fr(1, 1000), Fr(kappa).limit_denominator(1000) + Fr(1, 1000)
    eig = []
    for t in (Fr(ratio * (1 - 1e-9)).limit_denominator(10 ** 12), Fr(bound)):
        ritz = model.ritz(t, lo, hi)
        eig.append(np.linalg.eigvalsh(np.array([[value(f, mom) for f in row] for row in ritz])).min())
    return {'ratio': ratio, 'kappa': kappa, 'equalities off centre': worst, 'equalities centred': centred,
            'gram min eigenvalue': np.linalg.eigvalsh(gram).min(), 'ritz min eigenvalue at the ratio': eig[0],
            'ritz min eigenvalue at the bound': eig[1]}


if __name__ == '__main__':
    from verify_bounds import load
    data = load(sys.argv[1] if len(sys.argv) > 1 else 'certificates.json.gz')
    for kind in ('buckling', 'plate'):
        print(kind, ' '.join('%s=%.6g' % kv for kv in report(kind, Fr(data[kind]['t'])).items()))
