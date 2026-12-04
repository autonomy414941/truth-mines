#!/usr/bin/env python3
"""Clean-room interval check: circulant order-16 almost-Hadamard seed.

(i)  Q_{2pi/3}(C) > 0 for the Fourier-multiplier witness C.
(ii) Q_{pi/2} is negative definite on the full 256-dim real space of
     Hermitian 16x16 matrices (physical basis, no Fourier reduction).

Q_phi(C) = sum_ab Re(e^{i phi} (UC)_ab conj(S_ab))^2 / |U_ab| - Re tr(S^* U C^2)

Hypothesis (assumed, not proved here): theta_0 = 0, |theta_j - listed_j| <= 1e-11,
and s is the phase row of the U built below. Rigorous parts use Arb balls;
numpy only proposes a preconditioner. Checks are explicit if-tests (valid
under python -O); exit status is nonzero on any failure.
"""
import random
import sys

import numpy as np
from flint import acb, arb, arb_mat, ctx

ctx.prec = 128
N = 16
TH = """6.240306560271 2.868822117139 2.389181994234 0.732512772865
4.623096445795 4.554149641546 5.351695847842 5.389932745529 3.194231298411
4.386957422709 5.151415954210 2.131057143608 5.024113455286 1.946536126847
5.434630538975""".split()
LAM = [13, -42, 26, -16, -6, 0, 50, -21, 1, -11, -29, 30, -16, 12, -26, 35]
FAILS = []


def report(name, good, detail=""):
    print("%s %s%s" % ("PASS" if good else "FAIL", name, ": " + detail if detail else ""))
    if not good:
        FAILS.append(name)


def may_be_zero(x):
    return not (x > 0) and not (x < 0)


def eit(t):
    return acb(t.cos(), t.sin())


def csum(it):
    return sum(it, acb(0))


W = [eit(arb.pi() * k / 8) for k in range(N)]  # W[k] = omega^k, omega = exp(2 pi i / 16)


def seed(rad):
    th = [arb(0)] + [arb(t, rad) for t in TH]
    s = [eit(t) for t in th]
    a = [csum(s[j] * W[j * k % N] for j in range(N)) for k in range(N)]      # positive-exponent DFT
    v = [x / abs(x) for x in a]
    g = [csum(v[k] * W[-j * k % N] for k in range(N)) / N for j in range(N)]  # negative-exponent DFT / 16
    return s, a, g


# ---- seed enclosure and hypothesis consistency ---------------------------------
s, a, g = seed("1e-11")
nonzero = all(abs(x) > 0 for x in a + g)
report("seed: all |a_k| > 0 and |gamma_j| > 0", nonzero)
if not nonzero:
    sys.exit(1)
zs = [g[j] * s[j].conjugate() for j in range(N)]
report("hypothesis consistent: gamma_j / s_j may be real positive for every j",
       all(z.real > 0 and may_be_zero(z.imag) for z in zs))
s0, _, g0 = seed(None)
res = max(abs(float((g0[j] * s0[j].conjugate()).arg())) for j in range(N))
print("     midpoint fixed-point residual max_j |arg(gamma_j / s_j)| = %.2e" % res)

U = [[g[(l - i) % N] for l in range(N)] for i in range(N)]               # U_(i,i+j) = gamma_j
Sc = [[s[(l - i) % N].conjugate() for l in range(N)] for i in range(N)]  # conj(S), S = phase matrix
AU = [[abs(U[i][l]) for l in range(N)] for i in range(N)]


def mm(X, Y):
    return [[csum(X[i][k] * Y[k][j] for k in range(N)) for j in range(N)] for i in range(N)]


def Q(C, eph):
    UC = mm(U, C)
    UCC = mm(UC, C)
    q = arb(0)
    for i in range(N):
        for j in range(N):
            l = (eph * UC[i][j] * Sc[i][j]).real
            q = q + l * l / AU[i][j] - (Sc[i][j] * UCC[i][j]).real  # Re tr(S^* Y) = sum conj(S) Y
    return q


# ---- (i) positive curvature witness at phi = 2 pi / 3 ---------------------------
# C f_k = lam_k f_k with f_k(j) = omega^{jk} / 4  =>  C_jl = (1/16) sum_k lam_k omega^{(j-l)k}
CW = [[csum(LAM[k] * W[(i - j) * k % N] for k in range(N)) / N for j in range(N)] for i in range(N)]
n2 = sum((abs(z) ** 2 for row in CW for z in row), arb(0))
q1 = Q(CW, eit(2 * arb.pi() / 3))
report("(i) Q_{2pi/3}(C_witness) > 0", q1 > 0,
       "Q = %s, Q/||C||_F^2 = %s, ||C||_F^2 = %s" % (q1.str(10), (q1 / n2).str(10), n2.str(10)))

# ---- (ii) Gram of Q_{pi/2} in a Frobenius-orthonormal Hermitian basis ----------
I1 = acb(0, 1)
r2 = 1 / arb(2).sqrt()
ps, pa = acb(r2), acb(0, r2)
pairs = [(c, d) for c in range(N) for d in range(c + 1, N)]
basis = ([[(c, c, acb(1))] for c in range(N)]                 # E_cc
         + [[(c, d, ps), (d, c, ps)] for c, d in pairs]       # (E_cd + E_dc)/sqrt2
         + [[(c, d, pa), (d, c, -pa)] for c, d in pairs])     # i(E_cd - E_dc)/sqrt2
n = len(basis)


def coords(C):
    q2 = arb(2).sqrt()
    return ([C[c][c].real for c in range(N)] + [q2 * C[c][d].real for c, d in pairs]
            + [q2 * C[c][d].imag for c, d in pairs])


# first term: A[(a,b), p] = Re(i conj(S_ab) (U C_p)_ab), (U E_rc)_ab = U_ar delta_bc
A = [[arb(0) for _ in range(n)] for _ in range(N * N)]
for p, ent in enumerate(basis):
    for r, c, al in ent:
        for i in range(N):
            A[i * N + c][p] = A[i * N + c][p] + (I1 * Sc[i][c] * al * U[i][r]).real
WA = [[A[e][p] / AU[e // N][e % N] for p in range(n)] for e in range(N * N)]
G1 = arb_mat(A).transpose() * arb_mat(WA)

# second term: T_pq = tr(M C_p C_q), M = S^* U, tr(M E_{r1 c1} E_{r2 c2}) = delta_{c1 r2} M_{c2 r1}
M = [[csum(Sc[z][x] * U[z][y] for z in range(N)) for y in range(N)] for x in range(N)]
byrow = [[] for _ in range(N)]
for q, ent in enumerate(basis):
    for r, c, be in ent:
        byrow[r].append((q, c, be))
T = [[acb(0) for _ in range(n)] for _ in range(n)]
for p, ent in enumerate(basis):
    for r1, c1, al in ent:
        for q, c2, be in byrow[c1]:
            T[p][q] = T[p][q] + al * be * M[c2][r1]

# symmetrized ball enclosure E of the exact (symmetric) Gram matrix
E = [[None] * n for _ in range(n)]
for i in range(n):
    for j in range(i, n):
        E[i][j] = E[j][i] = (G1[i, j] + G1[j, i] - T[i][j].real - T[j][i].real) / 2


def qform(x):
    return sum((x[i] * sum((E[i][j] * x[j] for j in range(n)), arb(0)) for i in range(n)), arb(0))


rng = random.Random(2026)
CR = [[acb(0) for _ in range(N)] for _ in range(N)]
for c in range(N):
    CR[c][c] = acb(rng.randint(-9, 9))
for c, d in pairs:
    CR[c][d] = acb(rng.randint(-9, 9), rng.randint(-9, 9))
    CR[d][c] = CR[c][d].conjugate()
for name, C in (("witness C", CW), ("random Hermitian C", CR)):
    dq = Q(C, I1) - qform(coords(C))
    report("Gram reproduces direct Q_{pi/2}(%s)" % name, may_be_zero(dq), "difference %s" % dq.str(5))

# midpoint P (exact, symmetric) and entrywise radius bound ||G - P||_2 <= ||rad||_F
Gm = np.empty((n, n))
rho2 = arb(0)
for i in range(n):
    for j in range(n):
        Gm[i, j] = float(E[i][j].mid())
        rho2 = rho2 + E[i][j].rad() ** 2
rho = rho2.sqrt()
mu, V = np.linalg.eigh(-Gm)
print("     float estimate: spectrum of Gram(Q_{pi/2}) in [%.6g, %.6g]" % (-mu[-1], -mu[0]))

if mu[0] <= 0:
    report("(ii) numerical proposal: midpoint Gram negative definite", False)
else:
    # congruence H = X^T (-P - tI) X ~ I; Gershgorin on H > 0 implies X nonsingular
    # and -P - tI positive definite (Sylvester), i.e. lambda_max(P) < -t.
    t = 0.5 * float(mu[0])
    X = V / np.sqrt(mu - t)
    Xa = arb_mat([[arb(x) for x in row] for row in X.tolist()])
    Ka = arb_mat([[-E[i][j].mid() - (t if i == j else 0) for j in range(n)] for i in range(n)])
    H = Xa.transpose() * Ka * Xa
    gersh, gmin = True, float("inf")
    for i in range(n):
        m = H[i, i]
        for j in range(n):
            if j != i:
                m = m - abs(H[i, j])
        gersh = gersh and (m > 0)
        gmin = min(gmin, float(m.lower()))
    report("(ii-a) -P - tI positive definite (congruence + Gershgorin)", gersh,
           "t = %.6g, min Gershgorin margin %.3g" % (t, gmin))
    # Weyl: lambda_max(G) <= lambda_max(P) + ||G - P||_2 < -t + rho
    margin = arb(t) - rho
    report("(ii-b) perturbation ||G - P||_2 <= ||rad||_F < t", margin > 0,
           "||rad||_F <= %s" % rho.upper().str(5))
    if gersh and margin > 0:
        print("     certified: Q_{pi/2}(C) <= -%s * ||C||_F^2 for every Hermitian C (256 dims)"
              % margin.lower().str(8))

if FAILS:
    print("RESULT: FAIL (%s)" % "; ".join(FAILS))
    sys.exit(1)
print("RESULT: PASS -- (i) and (ii) certified, conditional on the stated seed hypothesis")
