"""Armas S3.6–S3.15. Keep pi out of the interval computation."""

from functools import reduce
from itertools import combinations
from operator import xor

from armas_poles import (
    Ophi,
    Opsi,
    Y,
    amp,
    ar,
    bounds,
    d,
    dp,
    g,
    gtt,
    h,
    idx,
    k,
    mass_scale,
    pair,
    phi,
    psi,
    r,
    sol,
    subsets,
    x,
)
from sympy import I, expand, prod, sqrt
from sympy import Rational as Q

s = x[1]
g0 = g[1]
y = (Y, d, d, d)
pairs = list(combinations(range(4), 2))
rot = (prod(sqrt(q - Y) for q in x), prod(sqrt(q - d) for q in x))
gamma = sum(1 / (s - q) for q in x if q != s)
assert gamma == Q(1, 6) - 1 / (1 + h)


def geometry(m):
    if m == 0:
        A, B, C, D = 1, 0, 0, 1
    else:
        i, j = sorted({1, 2, 3} - {m})
        A = x[i] * x[j] - x[0] * x[m]
        B = x[0] * x[m] * (x[i] + x[j]) - x[i] * x[j] * (x[0] + x[m])
        C = x[i] + x[j] - x[0] - x[m]
        D = -A
    dm, den = A * D - B * C, C * s + D
    root = (A * s + B) / den
    assert root == x[m ^ 1]
    nu = [A - C * t for t in y]
    la = [p * s + B - D * t for p, t in zip(nu, y)]
    return C, dm, den, root, nu, la


def const(e):
    rest = idx - set(e)
    pe = set(e) if 1 in e else rest
    j, l = sorted(idx - pe)
    (t,) = pe - {1}
    m, n = sorted(rest)
    te = (amp(e) ** 2 - 1) / g0**2 * ((s - x[j]) * (s - x[l]) - (s - x[t]) * (2 * s - x[j] - x[l]))
    return (x[m] - x[n]) ** 2 * prod(pair(t, e) for t in y) * te


def R(i, j):
    return amp((i, j)) * r(1, 1, (i, j))


def contract(i=None):
    # Symmetry of the first two entries cancels the factor 1/2.
    return sum(
        R(m, j)
        * R(j, n)
        * const((m, n))
        * (1 if i is None else (1 / (y[i] - x[m]) + 1 / (y[i] - x[n])) / 2)
        for m, n in pairs
        for j in idx - {m, n}
    )


def transform(A):
    return geometry(reduce(xor, A, 0))


Z = contract()
P = [contract(i) for i in (0, 1)]
for A in subsets((1, 2, 3)):
    C, dm, den, root, nu, la = transform(A)
    weight = prod(-(sol[j] ** 2) for j in A) / (g0 * dm**2)
    Z -= weight * (sum(nu[j] * prod(la[k1] for k1 in idx - {j}) for j in idx) - gamma * prod(la))
    for i in (0, 1):
        P[i] += weight * (
            (C - gamma * den) * prod(la[j] for j in idx - {i})
            + den * sum(nu[j] * prod(la[l] for l in idx - {i, j}) for j in idx - {i})
        )
Z = expand(Z)
P = [expand(rot[i] * p) for i, p in enumerate(P)]


def tau(A, e):
    C, dm, den, root, _, _ = transform(A)
    if root not in [x[u] for u in e]:
        return dm / (den**2 * prod(root - x[u] for u in e))
    (diff,) = [root - x[u] for u in e if root != x[u]]
    return C / (den * diff) + dm / (den**2 * diff**2)


def auxiliary(i, e):
    rest = idx - set(e)
    ops = rest if 0 in e else set(e)
    wt = sum(prod(sol[j] ** 2 for j in A) * tau(A, e) for A in subsets(ops))
    return R(*e) * pair(y[i], rest) * prod(pair(y[j], e) for j in idx - {i}) * wt


W = [expand(sum(auxiliary(i, e) for e in pairs)) for i in (0, 1)]
BJ = P[0] - 3 * k**2 * P[1] + k**3 * W[0] - 3 * k * W[1]
CJ = -W[0] + 3 * k**2 * W[1] - k**3 * P[0] + 3 * k * P[1]
U, V = phi[1] / (2 * I), -phi[2] / (2 * I)
tv, tu = phi[0] / (2 * I), psi[0] / (2 * I)
Jphi = -2 * I * (U * BJ + V * CJ - Z * tv)
Jpsi = -2 * I * (V * BJ + U * CJ + Z * tu)
Jphi, Jpsi = map(expand, (Jphi, Jpsi))
M = Q(3, 8) * mass_scale
Qe = -sqrt(3) * ((1 + k**2) * ar.K + 2 * k * ar.H) / g0
assert bounds(dp)[0] > 0 or bounds(dp)[1] < 0
abs_dp = dp if bounds(dp)[0] > 0 else -dp
# Divide 2M - 3 kappa A /(8 pi) - 3 Omega.J by pi.
gap = 2 * M - Q(3, 2) * abs_dp * (2 - h) - 3 * (Ophi * Jphi + Opsi * Jpsi)
# Normalize by 2M/pi = 3 mu / 4. This is 1 - h - Omega.J
# in the mass-one variables appearing in the vacuum transfer.
lo_norm, hi_norm = bounds(4 * gap / (3 * mass_scale))
assert Q(".3176") < lo_norm <= hi_norm < Q(".3177")
print("Normalized vacuum Smarr excess", float(lo_norm), float(hi_norm))
for name, val in zip(("M", "Q", "J_phi", "J_psi", "Smarr excess"), (M, Qe, Jphi, Jpsi, gap)):
    lo, hi = bounds(val)
    print(name, "in units of pi", tuple(map(float, (lo, hi))))
for val, low, high in [
    (M, 3849, 3850),
    (Qe, 2033, 2034),
    (Jphi, -43467, -43466),
    (Jpsi, -151721, -151720),
    (gap, 2445, 2446),
]:
    lo, hi = bounds(val)
    assert low < lo <= hi < high

# Armas (S7.9). Reverse the interval so the disc lies to the left.
# K^2 is the normalized spin squared in the Psi direction.
x_disc = 5 * abs_dp * (h + 1) / mass_scale
h_mass = 2 * abs_dp * (2 - h) / mass_scale
r_sq = -gtt(0, 1)
# In vacuum the right time moment equals this observable by the lapse equation.
moment = (h_mass + x_disc) * (x_disc * (1 / r_sq - 1) - 1)
k_sq = 16 * Jpsi**2 / mass_scale**3
ceiling = (1 - sqrt(r_sq)) * moment * (moment + h_mass)
for name, val, low, high in [
    ("disc", x_disc, ".0010", ".0011"),
    ("horizon", h_mass, ".00057", ".00058"),
    ("lapse", sqrt(r_sq), ".0105", ".0106"),
    ("inferred moment", moment, ".012", ".014"),
    ("vacuum spin bound", ceiling, ".0001", ".0002"),
    ("actual squared spin", k_sq, ".340", ".341"),
]:
    lo, hi = bounds(val)
    print(name, tuple(map(float, (lo, hi))))
    assert Q(low) < lo <= hi < Q(high)
assert bounds(k_sq)[0] > bounds(ceiling)[1]
print("The charged lens violates the exterior vacuum spin bound.")
