"""Evaluate the actual pole lengths of the Armas reference solution, ell=G5=1."""

from itertools import combinations

import armas as ar
import sympy as S
from sympy import I, Matrix, prod, sqrt
from sympy import Rational as Q

x, g, a, d, h, Y, t = ar.x, ar.g, ar.a, ar.d, ar.h, ar.Y, ar.t
b, c, k = S.symbols("b c k", real=True)
sol = [1, a, I * b, I * c]
alpha = 1 - k * k
idx = set(range(4))


def pair(y, e):
    return prod(sqrt(y - x[i]) for i in e)


def amp(e):
    return sol[max(e)] if 0 in e else -sol[sum(idx - set(e))]


def r(i, j, e):
    return sum((x[i] - x[m]) * (x[j] - x[m]) / g[m] for m in e)


# The four root permutations are XOR by the soliton label.
def transform(i, j, A):
    for m in A:
        i, j = j ^ m, i ^ m
    return i, j


def subsets(seq):
    for n in range(len(seq) + 1):
        yield from combinations(seq, n)


def H(i, j):
    z = 0
    for A in subsets([1, 2, 3]):
        l, m = transform(i, j, A)
        z -= (
            prod(-(sol[r0] ** 2) for r0 in A)
            * (x[l] - Y)
            * (x[l] - d)
            * (x[m] - d) ** 2
            / (x[l] - x[m]) ** 2
        )
    z *= (x[i] - x[j]) ** 2
    for e in combinations(idx, 2):
        l, m = e
        rest = idx - set(e)
        z += (
            (x[l] - x[m]) ** 2
            * pair(Y, rest)
            * pair(d, rest) ** 3
            * (1 - amp(e) ** 2)
            * sum(amp((l, u)) * amp((u, m)) * r(i, j, (l, u)) * r(i, j, (u, m)) for u in rest)
        )
    return S.expand(z)


def K(i, j):
    z = 0
    for e in combinations(idx, 2):
        rest = idx - set(e)
        for A in subsets(rest if 0 in e else set(e)):
            l, m = transform(i, j, A)
            z += (
                prod(-(sol[o] ** 2) for o in A)
                * pair(Y, e)
                * pair(d, e)
                * pair(d, rest) ** 2
                * amp(e)
                * r(l, m, e)
                / (x[l] - x[m])
            )
    return S.expand(z * (x[i] - x[j]) ** 2)


def C(i, j):
    return H(i, j) - k**2 * H(j, i) + 2 * k * K(i, j)


def UV(i, r):
    a1, a2, a3 = sol[1:]
    r0, r1, r2, r3 = r
    if i == 1:
        return -r1 + a2 * a3 * r0 - a1 * (
            a2 * r2 + a3 * r3
        ), -a1 * a2 * a3 * r1 + a1 * r0 - a2 * r3 - a3 * r2
    return -r2 - a2 * a3 * r3 + a1 * (
        a3 * r0 - a2 * r1
    ), -a1 * a2 * a3 * r2 - a1 * r3 + a2 * r0 - a3 * r1


def rod(i):
    raw = [I * t[0], I * t[1], t[2], t[3]]
    Rd = sqrt(32604)
    U, V = UV(i, raw)
    UY, VY = UV(i, [-Rd * sqrt(806) * r / (5200 * (Y - q)) for r, q in zip(raw, x)])
    Ud, Vd = UV(i, [Rd * r / (d - q) for r, q in zip(raw, x)])
    return Matrix([UY + 3 * k * Vd - 3 * k**2 * Ud - k**3 * VY, U, -V]), Matrix(
        [-VY - 3 * k * Ud + 3 * k**2 * Vd + k**3 * UY, -V, U]
    )


phi, psi = rod(1)
hor, _ = rod(2)
phi, psi = 2 * I * phi, 2 * I * psi
time = Matrix([alpha, 0, 0])


def det(A, B, C):
    return Matrix.hstack(A, B, C).det().expand()


dp = det(time, phi, psi)
W = det(hor, phi, psi)
# |det P|/kappa = 2 |W|. See S3.26.
mass_scale = 8 * ((1 + k**2) * ar.H + 2 * k * ar.K) / g[1]
# Certify root bracket and evaluate polynomial numerators by rational intervals.
lo = Q("-.568993414231670")
hi = Q("-.568993414231668")
assert ar.iv(ar.cubic(lo))[1] < 0 < ar.iv(ar.cubic(hi))[0]
ar.variable_ranges[k] = (lo, hi)


def bounds(z):
    expr = z.xreplace({b: ar.b, c: ar.c})
    # interval replacement for k only; the cached radical routine treats the root as a bounded variable
    return ar.iv(expr)


print("Checking reference angular lengths")
print("DP, W, mass scale:", *[tuple(map(float, bounds(z))) for z in (dp, W, mass_scale)])
lens = []
for i in [0, 1]:
    C0 = C(i, 2)
    lens.append(W * g[2] * g[i] / (2 * C0))
    print(
        "pole",
        i,
        "C",
        tuple(map(float, bounds(C0))),
        "signed length",
        tuple(map(float, bounds(lens[-1]))),
    )
print("signed normalized T", tuple(map(float, bounds(lens[0] * lens[1] / mass_scale))))
loT, hiT = bounds(-lens[0] * lens[1] / mass_scale)
assert Q(".00565817") < loT < hiT < Q(".00565818") < 1
# Cross-check the pole result using gTT=(OmegaPhi+B_i OmegaPsi)^2 F_i.
Ophi = det(time, hor, psi) / W
Opsi = det(time, phi, hor) / W


def gtt(i, j):
    return -(alpha**2) * (H(i, j) * H(j, i) + K(i, j) ** 2) / C(i, j) ** 2


for i in [0, 1]:
    diff = gtt(i, 2) - (Ophi - (2 if i == 0 else 0) * Opsi) ** 2 * lens[i] ** 2
    l, u = bounds(diff)
    print("cross-check residual at pole", i, float(l), float(u))
    assert -Q("1e-11") < l <= 0 <= u < Q("1e-11")
print("corner lapse squared", tuple(map(float, bounds(-gtt(0, 1)))))
assert Q("10264.12") < bounds(mass_scale)[0] < bounds(mass_scale)[1] < Q("10264.14")
for radius, L, U in [(lens[0], "9.20786", "9.20787"), (-lens[1], "6.30724", "6.30725")]:
    l, u = bounds(radius)
    assert Q(L) < l <= u < Q(U)
