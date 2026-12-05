#!/usr/bin/env python3
"""Exact independent verifier (stdlib only). Table support H(t) = 1 + b cos 4t, caustic support
g(t) = (1 - 9b cos 4t)/sqrt6, b = 1e-12. From the table point with normal t, the tangent lines touch
the caustic where its normal is t +- delta, tan(delta) = sqrt5, and billiard reflection swaps them.
Quantities are polynomials in c = cos t, s = sin t over Q(sqrt5), reduced mod c^2 + s^2 = 1 to the
canonical form A(c) + s B(c), so "== {}" is an identity for ALL t. t +- delta enters only as exact
coordinates (U, V) = sqrt6 (cos, sin)(t +- delta); no Fourier matching. Positivity: |c^i s^j| <= 1."""

import sys
from fractions import Fraction as F

B, Z = F(1, 10**12), (F(0), F(0))  # (a, r) in Q(sqrt5) means a + r*sqrt5


def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qmul(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qinv(x):  # a^2 - 5 r^2 != 0 for x != 0 since sqrt5 is irrational
    d = x[0] ** 2 - 5 * x[1] ** 2
    return (x[0] / d, -x[1] / d)


def norm(p):  # rewrite s^2 -> 1 - c^2 until s-degree <= 1; drop zeros
    out, work = {}, list(p.items())
    while work:
        (i, j), k = work.pop()
        if j >= 2:
            work += [((i, j - 2), k), ((i + 2, j - 2), (-k[0], -k[1]))]
        else:
            out[(i, j)] = qadd(out.get((i, j), Z), k)
    return {m: k for m, k in out.items() if k != Z}


def acc(terms):  # sum (monomial, coefficient) pairs, then reduce
    out = {}
    for m, k in terms:
        out[m] = qadd(out.get(m, Z), k)
    return norm(out)


def padd(*ps):
    return acc((m, k) for p in ps for m, k in p.items())


def pmul(p, q):
    return acc(
        ((i1 + i2, j1 + j2), qmul(k1, k2))
        for (i1, j1), k1 in p.items()
        for (i2, j2), k2 in q.items()
    )


def deriv(p):  # d/dt: dc/dt = -s, ds/dt = c (maps ideal c^2+s^2-1 into itself)
    return acc(
        [((i - 1, j + 1), (-i * k[0], -i * k[1])) for (i, j), k in p.items() if i]
        + [((i + 1, j - 1), (j * k[0], j * k[1])) for (i, j), k in p.items() if j]
    )


def const(a, r=0):
    return norm({(0, 0): (F(a), F(r))})


def scale(p, a, r=0):
    return pmul(const(a, r), p)


def sub(p, q):
    return padd(p, scale(q, -1))


def dot(u, v):
    return padd(pmul(u[0], v[0]), pmul(u[1], v[1]))


def cross(u, v):
    return sub(pmul(u[0], v[1]), pmul(u[1], v[0]))


def vsub(u, v):
    return (sub(u[0], v[0]), sub(u[1], v[1]))


def vderiv(u):
    return (deriv(u[0]), deriv(u[1]))


def cos4(x, y):  # Re (x + iy)^4 = |x + iy|^4 cos(4 arg(x + iy))
    x2, y2 = pmul(x, x), pmul(y, y)
    return padd(pmul(x2, x2), scale(pmul(x2, y2), -6), pmul(y2, y2))


C, S = {(1, 0): (F(1), F(0))}, {(0, 1): (F(1), F(0))}
n, SQ5 = (C, S), (F(0), F(1))


def envelope(h):  # boundary point with support h: h n + h' n', n' = (-s, c)
    return (sub(pmul(h, C), pmul(deriv(h), S)), padd(pmul(h, S), pmul(deriv(h), C)))


def frame(
    tau, sg
):  # sqrt(N) (cos, sin)(t + sg delta), tan delta = tau > 0, N = 1 + tau^2
    st = const(sg * tau[0], sg * tau[1])
    return sub(C, pmul(st, S)), padd(S, pmul(st, C)), qadd((F(1), F(0)), qmul(tau, tau))


def G_at(
    U, V, amp=-9 * B
):  # sqrt6 g(theta) = 1 + amp cos 4theta, (U, V) = sqrt6 n(theta)
    return padd(const(1), scale(cos4(U, V), amp / 36))


H = padd(const(1), scale(cos4(C, S), B))  # table support H(t)
G0 = padd(const(1), scale(cos4(C, S), -9 * B))  # sqrt6 g(t)
P = envelope(H)
T = vderiv(P)
P6 = (scale(P[0], 6), scale(P[1], 6))
FAILS, L5, U5 = [], F(2), F(9, 4)  # rational bracket 2 < sqrt5 < 9/4


def check(name, ok):
    print(("PASS  " if ok else "FAIL  ") + name)
    if not ok:
        FAILS.append(name)


def positive(p):  # rigorous for all real t since |c^i s^j| <= 1
    k0 = p.get((0, 0), Z)
    rest = sum((abs(k[0]) + abs(k[1]) * U5 for m, k in p.items() if m != (0, 0)), F(0))
    return k0[0] + k0[1] * (L5 if k0[1] > 0 else U5) - rest > 0


def ev(p, c, s):
    if any(irrational for _, irrational in p.values()):
        raise ArithmeticError("rank test expects rational coordinates")
    return sum((k[0] * c**i * s**j for (i, j), k in p.items()), F(0))


def conic_rank(curve):  # rank of rows [x^2, xy, y^2, x, y, 1]
    rows, rk = [], 0
    for m in (
        F(0),
        F(1, 2),
        F(1, 3),
        F(2, 3),
        F(1, 4),
        F(3),
        F(-1, 2),
        F(-2),
        F(-1, 3),
        F(5, 7),
    ):
        c, s = (
            (1 - m * m) / (1 + m * m),
            2 * m / (1 + m * m),
        )  # exact rational circle point
        x, y = ev(curve[0], c, s), ev(curve[1], c, s)
        rows.append([x * x, x * y, y * y, x, y, F(1)])
    for col in range(6):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(rk + 1, len(rows)):
            f = rows[i][col] / rows[rk][col]
            rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def fit(
    tau, sg
):  # unknown caustic sqrt(N) g(theta) = r + A cos 4theta; solve P.(U,V) == it
    U, V, N = frame(tau, sg)
    lhs, K = dot(P, (U, V)), pmul(cos4(U, V), const(*qinv(qmul(N, N))))
    m = min(key for key in K if key != (0, 0))  # one monomial forces A,
    A = qmul(lhs.get(m, Z), qinv(K[m]))
    rest = sub(lhs, pmul(const(*A), K))
    r = rest.get((0, 0), Z)  # the constant forces r,
    return r, A, sub(rest, const(*r))  # any leftover means no solution exists


check("rational bracket 2 < sqrt5 < 9/4", L5**2 < 5 < U5**2)
# 1. Two strictly convex ovals around the origin; the caustic lies strictly inside the table.
check(
    "P = H n + H' n' has normal n(t): P.n == H, P'.n == 0",
    dot(P, n) == H and dot(T, n) == {},
)
check(
    "table: H > 0, H + H'' > 0, |P'|^2 > 0 for all t",
    positive(H) and positive(padd(H, deriv(deriv(H)))) and positive(dot(T, T)),
)
check(
    "caustic: g > 0, g + g'' > 0 for all t",
    positive(G0) and positive(padd(G0, deriv(deriv(G0)))),
)
check(
    "strict containment g < H: 6 H^2 - (sqrt6 g)^2 > 0",
    positive(sub(scale(pmul(H, H), 6), pmul(G0, G0))),
)
# 2. Tangency: P lies on the caustic's support line with normal theta = t +- delta.
LINE = {}
for sg in (1, -1):
    U, V, N = frame(SQ5, sg)
    G, tag = G_at(U, V), f"[t{'+' if sg > 0 else '-'}delta] "
    Q6 = (
        padd(pmul(G, U), pmul(deriv(G), deriv(U))),
        padd(pmul(G, V), pmul(deriv(G), deriv(V))),
    )
    D = (V, scale(U, -1))  # = -sqrt6 n'(theta), along the tangent line
    check(
        tag + "N = 1 + tan^2 = 6 and U^2 + V^2 == 6",
        N == (6, 0) and dot((U, V), (U, V)) == const(6),
    )
    check(tag + "TANGENCY P.n(theta) == g(theta) for all t", dot(P, (U, V)) == G)
    check(
        tag
        + "6Q = 6(g n + g' n') lies on that line, Q'.n(theta) == 0, Q - P parallel to D",
        dot(Q6, (U, V)) == scale(G, 6)
        and dot(vderiv(Q6), (U, V)) == {}
        and cross(vsub(Q6, P6), D) == {},
    )
    LINE[sg] = (U, V, Q6, D)
# 3. Billiard reflection at P swaps the two tangent lines; rays run in the right order.
(Up, Vp, Qp, Din), (Um, Vm, Qm, Dout) = LINE[1], LINE[-1]
TT, DT2 = dot(T, T), scale(dot(Din, T), 2)
check(
    "lines distinct: (U+,V+) x (U-,V-) == -2 sqrt5",
    cross((Up, Vp), (Um, Vm)) == const(0, -2),
)
check(
    "REFLECTION in tangent T = P': |T|^2 Dout == 2 (Din.T) T - |T|^2 Din",
    all(pmul(TT, Dout[i]) == sub(pmul(DT2, T[i]), pmul(TT, Din[i])) for i in (0, 1)),
)
check(
    "Din.n == sqrt5 > 0 (toward wall), Dout.n == -sqrt5 < 0 (into table)",
    dot(Din, n) == const(0, 1) and dot(Dout, n) == const(0, -1),
)
check(
    "ray order for all t: (P - Q+).Din > 0, (Q- - P).Dout > 0",
    positive(dot(vsub(P6, Qp), Din)) and positive(dot(vsub(Qm, P6), Dout)),
)
# 4. Derivation: table + angle force the caustic; both signs give the same exact one.
for sg in (1, -1):
    r, A, left = fit(SQ5, sg)
    check(
        f"DERIVED sign {sg:+d}: forced caustic is exactly sqrt6 g = 1 - 9b cos 4theta",
        left == {} and r == (1, 0) and A == (-9 * B, 0),
    )
# 5. Negative controls: wrong amplitude, wrong angle (with any amplitude), non-convexity.
U, V, _ = frame(SQ5, 1)
for amp in (-8 * B, -10 * B, 9 * B, F(0)):
    check(
        f"control: amplitude {amp / B}b fails tangency",
        dot(P, (U, V)) != G_at(U, V, amp),
    )
for name, tau in (
    ("2", (F(2), F(0))),
    ("3", (F(3), F(0))),
    ("1/sqrt5", (F(0), F(1, 5))),
):
    for sg in (1, -1):
        check(
            f"control: tan(delta) = {name}, sign {sg:+d}: no radius/amplitude fits",
            fit(tau, sg)[2] != {},
        )
Hb = padd(const(1), scale(cos4(C, S), F(1, 10)))
check(
    "control: b = 1/10 table not convex (H + H'' = -1/2 at t = 0)",
    ev(padd(Hb, deriv(deriv(Hb))), F(1), F(0)) == F(-1, 2),
)
# 6. Nonconic: exact rational points of each curve satisfy no common conic.
Qc = envelope(G0)  # sqrt6 * caustic point (scaling preserves conics)
check(
    "table/caustic coordinates have rational coefficients",
    all(k[1] == 0 for p in P + Qc for k in p.values()),
)
check("NONCONIC table: 10 exact points, conic matrix rank 6", conic_rank(P) == 6)
check("NONCONIC caustic: 10 exact points, conic matrix rank 6", conic_rank(Qc) == 6)
check("control: 10 unit-circle points (a conic) give rank 5", conic_rank(n) == 5)
print(f"{len(FAILS)} FAILURE(S)" if FAILS else "ALL CHECKS PASSED")
sys.exit(1 if FAILS else 0)
