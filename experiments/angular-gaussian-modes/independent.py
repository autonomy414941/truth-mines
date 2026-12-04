#!/usr/bin/env python3
"""Numeric checks for the angular density of X ~ N(e, V), V e = e, det V = 1.
Supplements an analytical proof; standard library only (decimal, fractions)."""

from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import prod

getcontext().prec = 64
EPS, TOL, FAILS = D(10) ** -72, D(10) ** -45, []


def check(name, ok):
    print(("PASS  " if ok else "FAIL  ") + name)
    if not ok:
        FAILS.append(name)


def atan_inv(n):  # atan(1/n)
    x2, p, k = D(n * n), 1 / D(n), 0
    s = p
    while abs(p) > EPS:
        k += 1
        p = -p / x2
        s += p / (2 * k + 1)
    return s


PI = 16 * atan_inv(5) - 4 * atan_inv(239)
SQ = (PI / 2).sqrt()


def dec(f):
    return D(f.numerator) / D(f.denominator)


def cos_sin(x):
    c = s = D(0)
    t, k = D(1), 0
    while k < 8 or abs(t) > EPS:
        sg = 1 if k % 4 < 2 else -1
        if k % 2:
            s += sg * t
        else:
            c += sg * t
        k += 1
        t = t * x / k
    return c, s


def M(j, b):  # moment series: sum_k b^k/k! * int r^(j+k) exp(-r^2/2) dr
    I, s, k, p = [SQ, D(1)], D(0), 0, D(1)
    while True:
        while len(I) <= j + k:
            n = len(I) - 1
            I.append(n * I[n - 1])
        t = p * I[j + k]
        s += t
        if k > 10 and abs(t) < EPS:
            return s
        k += 1
        p = p * b / k


def M_ibp(j, b):
    """Compute M_0 by a Gaussian CDF series and propagate by parts."""
    e, p, n = D(0), b, 0
    while True:
        t = p / (2 * n + 1)
        e += t
        if abs(t) < EPS:
            break
        n += 1
        p = -p * b * b / (2 * n)
    m = [(b * b / 2).exp() * (SQ + e)]
    m.append(1 + b * m[0])
    for i in range(1, j):
        m.append(i * m[i - 1] + b * m[i])
    return m[j]


def H(d, b):
    return M(d + 1, b) / (d * M(d - 1, b))


def lamof(rho):
    return [1 / dec(r) for r in rho]


def dens(lam, u):  # closed form: (2pi)^(-d/2) e^(-1/2) q^(-d/2) M_(d-1)(t/sqrt q)
    d, t = len(u), u[0]
    r = (t * t + sum(l * x * x for l, x in zip(lam, u[1:]))).sqrt()
    return (
        prod(lam).sqrt()
        * (D(-1) / 2).exp()
        * M(d - 1, t / r)
        / (r**d * (2 * PI).sqrt() ** d)
    )


def dens_quad(lam, u):
    """Integrate the Cartesian Gaussian on a ray with r=exp(s), step 1/32."""
    d, h, tot = len(u), D(1) / 32, D(0)
    for k in range(-70 * 32, 4 * 32 + 1):
        r = (k * h).exp()
        x0 = r * u[0] - 1
        tot += (
            r**d
            * (-(x0 * x0 + sum(l * (r * x) ** 2 for l, x in zip(lam, u[1:]))) / 2).exp()
        )
    return prod(lam).sqrt() * tot * h / (2 * PI).sqrt() ** d


print("-- moments: IBP vs series, Cauchy-Schwarz, H_d")
for b in (F(1), F(-1), F(3, 5), F(-2, 7), F(0)):
    bd = dec(b)
    ms = [M(j, bd) for j in range(8)]
    check(
        f"b={b}: IBP recursion = moment series (j<8)",
        all(abs(ms[j] - M_ibp(j, bd)) <= TOL * ms[j] for j in range(8)),
    )
    check(
        f"b={b}: M_(j+1) = j M_(j-1) + b M_j",
        all(
            abs(ms[j + 1] - j * ms[j - 1] - bd * ms[j]) <= TOL * ms[j + 1]
            for j in range(1, 7)
        ),
    )
    check(
        f"b={b}: Cauchy-Schwarz M_j^2 < M_(j-1) M_(j+1)",
        all(ms[j] ** 2 < ms[j - 1] * ms[j + 1] for j in range(1, 7)),
    )
for d in range(2, 6):
    h1, hm = H(d, D(1)), H(d, D(-1))
    check(
        f"d={d}: H(-1)={hm:.6f} < H(0)=1 < H(1)={h1:.6f}",
        hm < 1 < h1 and abs(H(d, D(0)) - 1) <= TOL,
    )

print("-- surface density: closed form vs direct Gaussian radial integral (45 digits)")
EX = {
    "d=2 identity": ([F(1)], "north max"),
    "d=3 (6/5,5/6)": ([F(6, 5), F(5, 6)], "north max"),
    "d=3 (4,1/4)": ([F(4), F(1, 4)], "off-pole"),
    "d=4 (4,4,1/16)": ([F(4), F(4), F(1, 16)], "off-pole"),
    "d=5 (4,4,4,1/64)": ([F(4)] * 3 + [F(1, 64)], "off-pole"),
}
W = {2: [F(1)], 3: [F(3, 5), F(4, 5)], 4: [F(2, 3), F(1, 3), F(2, 3)], 5: [F(1, 2)] * 4}
for name, (rho, _) in EX.items():
    d = len(rho) + 1

    for t in (F(3, 5), F(-1, 3)):
        td = dec(t)
        s = (1 - td * td).sqrt()
        u = [td] + [s * dec(w) for w in W[d]]
        a, c = dens(lamof(rho), u), dens_quad(lamof(rho), u)
        check(
            f"{name}, t={t}: rel diff {abs(a - c) / c:.1e}",
            sum(w * w for w in W[d]) == 1 and abs(a - c) <= TOL * c,
        )
N, tot = 96, D(0)
for k in range(N):
    tot += dens([D(1)], list(cos_sin(2 * PI * k / N - PI)))
check("d=2 identity: total angular mass = 1", abs(tot * 2 * PI / N - 1) <= TOL)

print("-- exact Fraction pole curvature (coef = (d/2)(1-lam) -+ lam*R/2, R > 0)")
for name, (rho, _) in EX.items():
    d, det = len(rho) + 1, prod(rho)
    cn, cs = F(d, 2) * (1 - 1 / min(rho)), F(d, 2) * (1 - 1 / max(rho))
    check(
        f"{name}: det V = {det}; north coef bound {cn} <= 0 rejects north local min",
        det == 1 and cn <= 0,
    )
    check(
        f"{name}: south coef bound {cs} >= 0 rejects south local max",
        det == 1 and cs >= 0,
    )
bad = [F(2), F(2)]
z = [D(0), D(0)]
c = (1 - D(10) ** -4).sqrt()
fN = dens(lamof(bad), [D(1)] + z)
check(
    "control rho=(2,2), det 4: exact bound 3/4 > 0 and sampled meridians rise from the north pole",
    bad[0] * bad[1] != 1
    and F(3, 2) * (1 - F(1, 2)) > 0
    and all(
        dens(lamof(bad), [c] + [D(1) / 100 if j == i else D(0) for j in range(2)]) > fN
        for i in range(2)
    ),
)

print("-- mode classification on fixed examples")
for name, (rho, want) in EX.items():
    d, lam = len(rho) + 1, lamof(rho)
    h1, hm = H(d, D(1)), H(d, D(-1))
    cls = "north max" if max(map(dec, rho)) <= h1 else "off-pole"
    s = D(1) / 100
    c = (1 - s * s).sqrt()
    z = [D(0)] * (d - 1)
    fN, fS, ok = dens(lam, [D(1)] + z), dens(lam, [D(-1)] + z), cls == want
    for i in range(d - 1):
        v = z[:]
        v[i] = s
        ok = (
            ok
            and (dens(lam, [c] + v) > fN) == (dec(rho[i]) > h1)
            and (dens(lam, [-c] + v) > fS) == (dec(rho[i]) > hm)
        )
    check(f"{name}: '{cls}'; pole second-order signs match rho_i vs H_d(+-1)", ok)
    if cls == "off-pole":
        i = max(range(d - 1), key=lambda j: rho[j])
        g = []
        for k in range(61):
            t = 1 - D(k) / 30
            v = z[:]
            v[i] = (1 - t * t).sqrt()
            g.append(dens(lam, [t] + v))
        k = max(range(61), key=g.__getitem__)
        check(
            f"{name}: interior bracket t in ({1 - D(k + 1) / 30:.3f}, {1 - D(k - 1) / 30:.3f}) beats both poles",
            0 < k < 60 and g[k - 1] < g[k] > g[k + 1] and g[k] > max(g[0], g[60]),
        )
        if d == 3:
            t = 1 - D(k) / 30
            s = (1 - t * t).sqrt()
            eta = D(1) / 100
            v = [s * (1 - eta * eta).sqrt(), s * eta]
            check(
                f"{name}: transverse displacement lowers the density at the sampled latitude",
                dens(lam, [t] + v) < g[k],
            )

        if d in (4, 5):
            top = [j for j in range(d - 1) if rho[j] == max(rho)]
            weights = (F(3, 5), F(4, 5)) if d == 4 else (F(1, 3), F(2, 3), F(2, 3))
            t = 1 - D(k) / 30
            amplitude = (1 - t * t).sqrt()
            rotated = z[:]
            for j, component in zip(top, weights):
                rotated[j] = amplitude * dec(component)
            check(
                f"{name}: density is constant on the rotated top eigensphere",
                len(top) == len(weights)
                and sum(w * w for w in weights) == 1
                and abs(dens(lam, [t] + rotated) / g[k] - 1) <= TOL,
            )

print(
    "-- equality rho = H_3(+-1): strict inward value comparison (d=3, rho = (h, 1/h))"
)
d = 3
for b, sg, lab in ((D(1), 1, "north"), (D(-1), -1, "south")):
    h = H(d, b)
    lam = [1 / h, h]
    L1 = M(d, b) / M(d - 1, b)
    L2 = M(d + 1, b) / M(d - 1, b) - L1 * L1
    K = (
        L2 - sg * L1 - 2 * L1 * L1 / d
    )  # x^2 coefficient of log f is K lam^2 / 8, x = sin^2
    f0 = dens(lam, [D(sg), D(0), D(0)])
    for x in (D(10) ** -6, D(10) ** -8):
        fx = dens(lam, [sg * (1 - x).sqrt(), x.sqrt(), D(0)])
        delta = (fx / f0).ln()
        check(
            f"{lab} equality, x={x:.0e}: inward value {'below' if fx < f0 else 'above'} pole, K={K:.4f}",
            sg * K < 0
            and sg * (fx - f0) < 0
            and abs(delta / (K * lam[0] ** 2 / 8 * x * x) - 1) < 1000 * x,
        )

print(f"\n{len(FAILS)} failure(s)" if FAILS else "\nall checks passed")
raise SystemExit(1 if FAILS else 0)
