"""Exact tests of the two-scale projected Ricci identities, with SymPy."""
import runpy
from itertools import product
from pathlib import Path

from sympy import I, Matrix, eye, expand, symbols, zeros, Rational as R

core = runpy.run_path(str(Path(__file__).resolve().parents[1] / "ResonantTransfer/check.py"))
G, n, L, Lp, N, T = (core[k] for k in ["G", "dr", "L", "Lp", "N", "T"])
waves, mixed, sym, eq = (core[k] for k in ["waves", "mixed", "sym", "eq"])


def dot(P, Q):
    return (P.T*G*Q)[0]


def pair(A, B):
    return (G*A*G*B).trace()


def ric(U, H):
    return (sym(U, H*G*U)-dot(U, U)*H-U*U.T*(G*H).trace())/2


def ein(U, H):
    M = ric(U, H)
    return M-G*(G*M).trace()/2


def finite():
    # Use the generating polynomial basis, including the factors -1/2, 1/4.
    from math import comb

    def wave(m, a):
        U, E = waves(m, a)
        return U, [E[0], E[1], E[2], -E[3]/2, E[4]/4]

    proj = eye(5)-n*n.T-N*N.T
    m, a = symbols("m a", real=True, nonzero=True)
    P, E = wave(m, a)
    Q, F = wave(-m, a)
    S, H = wave(0, 2*a)
    eq(P+Q, S, "sum")
    eq(dot(P, Q), 0, "complex incidence")
    for i, j in product(range(5), repeat=2):
        A, B = E[i], F[j]
        eq(ric(P, A), zeros(5), "first kernel")
        eq(ric(Q, B), zeros(5), "second kernel")
        M = mixed(P, Q, A, B)
        eq(M*G*S, S*(G*M).trace()/2, "mixed Bianchi")
        expected = -2*a*a*m*m*comb(i+j, i)*H[i+j] if i+j < 5 else zeros(5)
        eq(proj*M*proj, expected, "finite generating basis product")
        eq(M[4, 4], (Q.T*G*A*G*Q)[0]*B[4, 4]/2+(P.T*G*B*G*P)[0]*A[4, 4]/2
           -(T.T*G*A*G*Q)[0]*(T.T*G*B*G*P)[0], "Killing contraction")
    print("Symbolic 25 finite products, Bianchi identity and three central channels passed")


def opposite():
    # Include full spacetime gauge, non-Gaussian screen representatives,
    # and a nonnull example where the kernel is entirely gauge.
    x = symbols("x")
    D = Matrix(symbols("d0:5"))
    count = 0
    for W in [L, Lp, N]:
        U = I*W
        gauges = [sym(W, eye(5)[:, k]) for k in range(5)]
        tt = [] if W == N else [n*n.T-N*N.T, T*T.T-N*N.T, sym(n, T), sym(n, N), sym(N, T)]
        for A, B in product(gauges+tt, repeat=2):
            eq(ric(U, A), zeros(5), "boundary kernel")
            M = mixed(U, -U, A, B)
            dE = ein(U+x*D, A).diff(x).subs(x, 0)
            screen = pair(A, B) if A in tt and B in tt else 0
            eq(M, -screen*W*W.T/2, "Rosen or gauge")
            eq(pair(dE, B), -screen*dot(U, D), "derivative of action")
            count += 1
    print(f"{count} opposite symbols, gauge cancellation and action derivatives passed")


def analytic_limits():
    # Vary the null direction so both normal and angular tests are nontrivial.
    W = L+2*n+3*N-R(13, 2)*Lp
    eq(dot(W, W), 0, "tilted null")
    V = N-3*Lp
    eq(dot(V, W), 0, "tilted screen")
    A, B = V*V.T-T*T.T, sym(V, T)
    z, a, r = symbols("z a r", nonzero=True, real=True)
    U = I*z*W+a*n
    Q = -I*z*W+a*n+I*r*N
    for M in [A, B, sym(W, T), sym(W, Lp)]:
        eq(ric(I*W, M), zeros(5), "tilted kernel")
        screen = pair(A, M)
        val = expand(pair(ein(-Q, A)-ein(U, A), M))
        eq(val.coeff(z, 2), 0, "commuting order")
        eq(val.coeff(z, 1), -(3*r-4*I*a)*screen, "test shift")
    W = L
    u, v, p, q = symbols("u v p q")
    A = u*(T*T.T-N*N.T)+v*sym(N, T)
    B = p*(T*T.T-N*N.T)+q*sym(N, T)
    eq(pair(A, B), 2*(u*p+v*q), "Gaussian high screen")
    eq(mixed(I*W, -I*W, A, B), -(u*p+v*q)*W*W.T, "high coefficient")
    print("Tilted stress, complex commutator shift and Gaussian screen reduction passed")


def ranks():
    # The change of kernel dimension at the sphere is essential.
    basis = [sym(eye(5)[:, i], eye(5)[:, j]) for i in range(1, 5) for j in range(i, 5)]
    for U, expected in [(n+I*N, 5), (n+I*L, 0), (n+I*(L+N), 5),
                        (I*L, 6), (I*N, 4), (I*(L+n-Lp/2), 5)]:
        op = Matrix.hstack(*(ric(U, H).reshape(25, 1) for H in basis))
        if len(basis)-op.rank() != expected:
            raise AssertionError((U, op.rank()))
    print("Gaussian kernel ranks, including boundary gauge modes, passed")


if __name__ == "__main__":
    ranks()
    finite()
    opposite()
    analytic_limits()
