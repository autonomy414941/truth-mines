#!/usr/bin/env python3
"""Independent exact verifier for complex bipartite Gram matrices.

Claim under test, for C = [[I_n, X], [X^*, I_m]] positive semidefinite (iff ||X||_op <= 1):
    P = per(C)  >=  Q = per(C o conj(C)),          o = entrywise product,
    log(P/Q)    >=  sum_ij y_ij (1 - y_ij) / 648,    y_ij = |X_ij|^2.
per(conj C) = conj(per C) = per(C) for Hermitian C, so the comparison with content is against
C o conj(C) = [[I, Y], [Y^T, I]], Y = (|X_ij|^2); the script checks both facts.

Method: Gaussian rationals are Fraction pairs. Permanents are computed (a) from the definition
(sum over permutations, pruning only exactly-zero factors; unpruned enumeration on tiny sizes)
and (b) by the block expansion per([[I, B], [B', I]]) = sum_{|S|=|T|} per(B[S,T]) per(B'[T,S]).
The log gap is certified by the sufficient inequality P >= Q*hi with rational hi >= exp(gap).
Deliberately false claims are refuted by a necessary condition evaluating False (e.g. P < Q*lo).
"""
import hashlib
import math
import sys
from fractions import Fraction as Fr
from itertools import combinations, permutations


# bookkeeping
STATS, FAILS, MIN_MARGIN = {}, [], []
DIGEST = hashlib.sha256()


def bump(key, k=1):
    STATS[key] = STATS.get(key, 0) + k


def check(label, cond):
    """True claim; cond is a sufficient certificate and must hold."""
    bump("checks_true_claims")
    if not cond:
        FAILS.append(label)
        print("FAIL      " + label)


def refute(label, cond):
    """Deliberately false claim; cond is a necessary consequence of it and must be False."""
    bump("checks_false_claims")
    if cond:
        FAILS.append("not refuted: " + label)
        print("FAIL      not refuted: " + label)
    else:
        bump("false_claims_refuted")
        print("XFAIL ok  " + label)


# Gaussian rationals
class G:
    """Exact Gaussian rational re + im*i with Fraction parts."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = re if type(re) is Fr else Fr(re)
        self.im = im if type(im) is Fr else Fr(im)

    @staticmethod
    def of(v):
        return v if isinstance(v, G) else G(v)

    def __add__(self, o):
        o = G.of(o)
        return G(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __sub__(self, o):
        o = G.of(o)
        return G(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return G.of(o) - self

    def __neg__(self):
        return G(-self.re, -self.im)

    def __mul__(self, o):
        o = G.of(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = G.of(o)
        n = o.abs2()
        return self * G(o.re / n, -o.im / n)

    def __eq__(self, o):
        o = G.of(o)
        return self.re == o.re and self.im == o.im

    def conj(self):
        return G(self.re, -self.im)

    def abs2(self):
        return self.re * self.re + self.im * self.im

    def zero(self):
        return self.re == 0 and self.im == 0


def g(a, b=0, d=1):
    """(a + b i) / d."""
    return G(Fr(a) / d, Fr(b) / d)


# matrices
def eye(n):
    return [[G(int(i == j)) for j in range(n)] for i in range(n)]


def star(A):
    return [[A[i][j].conj() for i in range(len(A))] for j in range(len(A[0]))]


def transpose(A):
    return [list(col) for col in zip(*A)]


def conjm(A):
    return [[x.conj() for x in row] for row in A]


def matmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), G()) for j in range(len(B[0]))]
            for i in range(len(A))]


def matadd(A, B, sign=1):
    return [[a + b * sign for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def hadamard(A, B):
    return [[a * b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def scale(A, d):
    """diag(d) A diag(d)."""
    return [[d[i] * A[i][j] * d[j] for j in range(len(A))] for i in range(len(A))]


def bip(X):
    """C = [[I_n, X], [X^*, I_m]]."""
    n, m = len(X), len(X[0])
    Xs = star(X)
    return ([[G(int(i == j)) for j in range(n)] + list(X[i]) for i in range(n)] +
            [list(Xs[j]) + [G(int(j == k)) for k in range(m)] for j in range(m)])


def det(A):
    M, d = [row[:] for row in A], G(1)
    n = len(M)
    for c in range(n):
        p = next((r for r in range(c, n) if not M[r][c].zero()), None)
        if p is None:
            return G()
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d = d * M[c][c]
        for r in range(c + 1, n):
            if not M[r][c].zero():
                f = M[r][c] / M[c][c]
                M[r] = [M[r][j] - f * M[c][j] for j in range(n)]
    return d


def inverse(A):
    n = len(A)
    M = [A[i][:] + [G(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if not M[r][c].zero())
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [v / piv for v in M[c]]
        for r in range(n):
            if r != c and not M[r][c].zero():
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [row[n:] for row in M]


# permanents
def per_direct(A):
    """Definition: sum over permutations s of prod_i A[i][s(i)], depth-first over rows;
    a branch is cut only when its factor is exactly zero (so each leaf is a nonzero term)."""
    n = len(A)

    def rec(i, used):
        if i == n:
            bump("direct_nonzero_terms")
            return G(1)
        total = G()
        for j in range(n):
            if not (used >> j) & 1 and not A[i][j].zero():
                total = total + A[i][j] * rec(i + 1, used | (1 << j))
        return total

    return rec(0, 0)


def per_perm(M):
    """Unpruned enumeration with itertools.permutations (separate code path)."""
    total = G()
    for s in permutations(range(len(M))):
        t = G(1)
        for i, j in enumerate(s):
            t = t * M[i][j]
        total = total + t
    return total


def per_block(B, Bt):
    """per([[I, B], [Bt, I]]): a permutation fixes some points and pairs a row set S of the top
    block with a set T of the bottom block, so per = sum_{|S|=|T|} per(B[S,T]) per(Bt[T,S])."""
    n, m = len(B), len(B[0])
    total = G()
    for k in range(min(n, m) + 1):
        for S in combinations(range(n), k):
            for T in combinations(range(m), k):
                total = total + (per_perm([[B[i][j] for j in T] for i in S]) *
                                 per_perm([[Bt[j][i] for i in S] for j in T]))
    return total


# PSD tests
def is_hermitian(H):
    return all(H[i][j] == H[j][i].conj() for i in range(len(H)) for j in range(len(H)))


def is_psd(H):
    """Hermitian elimination: pivot > 0 -> Schur complement; pivot == 0 -> its row must vanish."""
    if not is_hermitian(H):
        return False
    while H:
        p, rest = H[0][0].re, range(1, len(H))
        if p < 0:
            return False
        if p == 0:
            if any(not H[0][j].zero() for j in rest):
                return False
            H = [[H[i][j] for j in rest] for i in rest]
        else:
            H = [[H[i][j] - H[i][0] * H[0][j] / p for j in rest] for i in rest]
    return True


def is_psd_minors(H):
    """Independent test: every principal minor is real and >= 0."""
    if not is_hermitian(H):
        return False
    for k in range(1, len(H) + 1):
        for idx in combinations(range(len(H)), k):
            dm = det([[H[i][j] for j in idx] for i in idx])
            if dm.im != 0 or dm.re < 0:
                return False
    return True


# phases, exp bounds, misc
def cycle_phases(X):
    """Nonzero products x[a][c] conj(x[b][c]) x[b][d] conj(x[a][d]) over 4-cycles. They are fixed
    by switching X -> D1 X D2 (unimodular diagonals) and positive for |X|, so a nonreal one
    certifies that X is not switchable to |X|."""
    out = []
    for a, b in combinations(range(len(X)), 2):
        for c, d in combinations(range(len(X[0])), 2):
            z = X[a][c] * X[b][c].conj() * X[b][d] * X[a][d].conj()
            if not z.zero():
                out.append(z)
    return out


def nonreal_cycle(X):
    return any(z.im != 0 for z in cycle_phases(X))


def exp_bounds(t, N=10):
    """Rationals lo <= exp(t) <= hi for rational t >= 0. lo: degree-N Taylor sum. hi: for t <= 1,
    lo + 3 t^(N+1)/(N+1)! (Lagrange, e^xi <= e < 3); for t > 1, 3^ceil(t)."""
    t = Fr(t)
    term = lo = Fr(1)
    for k in range(1, N + 1):
        term = term * t / k
        lo += term
    hi = lo + 3 * term * t / (N + 1) if t <= 1 else Fr(3) ** math.ceil(t)
    return lo, hi


def dec(x, digits=6):
    """Truncated decimal string of a Fraction using integer arithmetic only."""
    x = Fr(x)
    sign, x = ("-" if x < 0 else ""), abs(x)
    q = x.numerator * 10 ** digits // x.denominator
    return f"{sign}{q // 10 ** digits}.{q % 10 ** digits:0{digits}d}"


class LCG:
    """64-bit LCG: replayable independent of library versions."""
    def __init__(self, seed):
        self.state = seed

    def below(self, k):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.state >> 33) % k


def random_contraction(rng, n, m, interior):
    """Gaussian-integer M divided by the smallest s in (1/4)Z with ||M/s|| <= 1 (near the PSD
    boundary), or by one grid step more when interior is set."""
    while True:
        M = [[G() if rng.below(4) == 0 else G(rng.below(5) - 2, rng.below(5) - 2)
              for _ in range(m)] for _ in range(n)]
        if any(not x.zero() for row in M for x in row):
            break
    MM = matmul(M, star(M))

    def fits(q):  # ||M|| <= q/4  <=>  (q/4)^2 I - M M^* is PSD
        s2 = Fr(q * q, 16)
        return is_psd([[(s2 if i == j else 0) - MM[i][j] for j in range(n)] for i in range(n)])

    q = 4 * (math.isqrt(int(sum((x.abs2() for row in M for x in row), Fr(0)))) + 1)
    while q > 1 and fits(q - 1):
        q -= 1
    s = Fr(q + (1 if interior else 0), 4)
    return [[x / s for x in row] for row in M]


# per-case verification
def analyze(label, X, show=False):
    n, m = len(X), len(X[0])
    C = bip(X)
    Y = [[G(x.abs2()) for x in row] for row in X]
    H = hadamard(C, conjm(C))
    psd = is_psd(C)
    check(f"{label}: C is PSD", psd)
    check(f"{label}: test on I - X X^* agrees", is_psd(matadd(eye(n), matmul(X, star(X)), -1)) == psd)
    if n + m <= 6:
        bump("psd_minor_crosschecks")
        check(f"{label}: all-principal-minors test agrees", is_psd_minors(C) == psd)
    check(f"{label}: C o conj(C) == [[I, Y], [Y^T, I]]", H == bip(Y))
    check(f"{label}: C o conj(C) is PSD (Schur product theorem)", is_psd(H))
    Pg, Qg = per_block(X, star(X)), per_block(Y, transpose(Y))
    check(f"{label}: direct per(C) == block expansion", per_direct(C) == Pg)
    check(f"{label}: direct per(C o conj C) == block expansion", per_direct(H) == Qg)
    check(f"{label}: per(conj C) == per(C)", per_direct(conjm(C)) == Pg)
    bump("direct_crosschecks")
    if n + m <= 5:
        bump("unpruned_enumeration_crosschecks")
        check(f"{label}: unpruned enumeration agrees", per_perm(C) == Pg and per_perm(H) == Qg)
    check(f"{label}: P and Q are real", Pg.im == 0 and Qg.im == 0)
    P, Q = Pg.re, Qg.re
    ys = [x.abs2() for row in X for x in row]
    gap = sum((y * (1 - y) for y in ys), Fr(0)) / 648
    hi = exp_bounds(gap)[1]
    check(f"{label}: P >= Q", P >= Q)
    if any(0 < y < 1 for y in ys):
        bump("strict_cases")
        check(f"{label}: P > Q (some y in (0,1))", P > Q)
        margin = P / (Q * hi)
        if not MIN_MARGIN or margin < MIN_MARGIN[0]:
            MIN_MARGIN[:] = [margin, label]
    else:
        bump("equality_cases")
        check(f"{label}: P == Q and gap == 0 (all y in {{0,1}})", P == Q and gap == 0)
    certified = P >= Q * hi
    check(f"{label}: log(P/Q) >= sum y(1-y)/648 via P >= Q*hi, hi >= exp(gap)", certified)
    bump("gap_certified" if certified else "gap_not_certified")
    if nonreal_cycle(X):
        bump("cases_with_nonreal_4cycle")
    bump("cases")
    DIGEST.update(f"{label}|{P}|{Q}|{gap}\n".encode())
    if show:
        print(f"  {label}\n    P = {P}, Q = {Q}, P/Q ~ {dec(P / Q)}, gap ~ {dec(gap, 9)}, "
              f"P/(Q*hi) ~ {dec(P / (Q * hi))}")
    return P, Q, gap


def main():
    print("== exp bracket sanity ==")
    lo1, hi1 = exp_bounds(Fr(1))
    check("lo(1) <= 2.718281829, hi(1) >= 2.718281828",
          lo1 <= Fr(2718281829, 10 ** 9) and hi1 >= Fr(2718281828, 10 ** 9) and lo1 <= hi1)
    check("exp bounds at 0 are exactly (1, 1)", exp_bounds(Fr(0)) == (1, 1))

    print("== named cases ==")
    P, Q, _ = analyze("equality edge: X = 0 (2x3)", [[G()] * 3 for _ in range(2)], show=True)
    check("X = 0: P == Q == 1", P == 1 and Q == 1)

    XB = [[G(), g(3, 4, 5), G()], [g(0, 1), G(), G()]]
    P, Q, _ = analyze("equality edge: partial permutation with phases (3+4i)/5 and i (2x3)", XB, show=True)
    check("XB: P == Q == 4 and det C == 0", P == 4 and Q == 4 and det(bip(XB)) == 0)
    refute("XB has a strict gap P > Q", P > Q)

    XC = [[g(1, 0, 2), g(1, 0, 2)], [g(1, 0, 2), g(0, 1, 2)]]
    P, Q, _ = analyze("complex nonswitchable, interior (2x2): X = [[1,1],[1,i]]/2", XC, show=True)
    check("XC: hand values P = 17/8, Q = 81/64", P == Fr(17, 8) and Q == Fr(81, 64))
    check("XC: the 4-cycle product is i/16 (nonreal)", cycle_phases(XC) == [g(0, 1, 16)])
    check("XC: det C == 1/8 > 0 (strictly inside PSD cone)", det(bip(XC)) == Fr(1, 8))
    refute("XC is switchable to |X| (needs every 4-cycle product > 0)",
           all(z.im == 0 and z.re > 0 for z in cycle_phases(XC)))
    refute("conjugate dropped: sum_ST per(X_ST)^2 == per(C)", per_block(XC, transpose(XC)) == P)

    XD = [[g(1, 1, 2), g(1, 0, 2), g(1, 0, 2)], [g(1, 0, 2), g(-1, 0, 2), g(0, 1, 2)]]
    P_D, Q_D, _ = analyze("complex nonswitchable on PSD boundary (2x3), orthogonal rows", XD, show=True)
    check("XD: hand values P = 3, Q = 211/128", P_D == 3 and Q_D == Fr(211, 128))
    check("XD: X X^* = diag(1, 3/4), det C == 0",
          matmul(XD, star(XD)) == [[G(1), G()], [G(), g(3, 0, 4)]] and det(bip(XD)) == 0)
    check("XD: some 4-cycle product is nonreal", nonreal_cycle(XD))
    refute("literal reading is strict: per(C) != per(conj C)", per_direct(conjm(bip(XD))) != P_D)

    XE = [[g(3, 0, 5), g(4, 0, 5)], [g(-4, 0, 5), g(3, 0, 5)]]
    P_E, Q_E, gap_E = analyze("real orthogonal on PSD boundary (2x2), negative 4-cycle", XE, show=True)
    check("XE: hand values P = 4(1-pq), Q = 4(1-pq)^2, pq = 144/625",
          P_E == Fr(1924, 625) and Q_E == Fr(925444, 390625))
    refute("XE: gap with constant 1 instead of 1/648 (necessary: P >= Q*lo)",
           P_E >= Q_E * exp_bounds(gap_E * 648)[0])

    analyze("Hadamard type t = 7/10, just inside PSD cone (2x2)",
            [[g(7, 0, 10), g(7, 0, 10)], [g(7, 0, 10), g(-7, 0, 10)]], show=True)

    XZ = [[G(), g(1, 1, 3), g(1, 0, 3)], [g(1, 0, 3), G(), g(0, 1, 3)], [g(0, 1, 3), g(1, 0, 3), G()]]
    analyze("zero-diagonal X (3x3), ||X||^2 <= 7/9", XZ, show=True)
    z6 = XZ[0][1] * XZ[2][1].conj() * XZ[2][0] * XZ[1][0].conj() * XZ[1][2] * XZ[0][2].conj()
    check("XZ: all 4-cycles vanish; 6-cycle product -(1+i)/729 is nonreal",
          cycle_phases(XZ) == [] and z6 == g(-1, -1, 729))

    print("== negative control: entries inside the unit disk, PSD violated ==")
    t = Fr(9, 10)
    XN = [[G(t), G(t)], [G(t), G(-t)]]
    CN, YN = bip(XN), [[G(x.abs2()) for x in r] for r in XN]
    HN = hadamard(CN, conjm(CN))
    check("XN: all |x_ij| < 1", all(x.abs2() < 1 for r in XN for x in r))
    check("XN: non-PSD by elimination, principal minors and I - X X^*",
          not is_psd(CN) and not is_psd_minors(CN) and
          not is_psd(matadd(eye(2), matmul(XN, star(XN)), -1)))
    PN, QN = per_direct(CN), per_direct(HN)
    check("XN: direct permanents match the expansion",
          PN == per_block(XN, star(XN)) and QN == per_block(YN, transpose(YN)))
    s = t * t
    check("XN: hand values P = 1 + 4s, Q = 1 + 4s^2 + 4s^4, s = 81/100",
          PN == 1 + 4 * s and QN == 1 + 4 * s ** 2 + 4 * s ** 4)
    print(f"    P = {PN.re}, Q = {QN.re}, P/Q ~ {dec(PN.re / QN.re)}")
    refute("XN: C is PSD", is_psd(CN))
    refute("XN: per(C) >= per(C o conj C) without PSD", PN.re >= QN.re)
    refute("XN: log gap without PSD (necessary: P >= Q*lo)",
           PN.re >= QN.re * exp_bounds(4 * s * (1 - s) / 648)[0])

    print("== positive diagonal scaling and zero diagonal ==")
    CD = bip(XD)
    d = [G(2), g(1, 0, 3), g(5, 0, 2), g(3, 0, 7), G(1)]
    A = scale(CD, d)
    pd = math.prod(x.re for x in d)
    PA, QA = per_direct(A), per_direct(hadamard(A, conjm(A)))
    check("scaling: DCD is PSD (both tests)", is_psd(A) and is_psd_minors(A))
    check("scaling: per(DCD) == det(D)^2 per(C)", PA == pd ** 2 * P_D)
    check("scaling: per(DCD o conj) == det(D)^4 per(C o conj C)", QA == pd ** 4 * Q_D)
    check("scaling: per(A) prod a_ii >= per(A o conj A)",
          PA.re * math.prod(A[i][i].re for i in range(5)) >= QA.re)
    check("scaling: |a_ij|^2/(a_ii a_jj) recovers y_ij",
          all(A[i][2 + j].abs2() / (A[i][i].re * A[2 + j][2 + j].re) == XD[i][j].abs2()
              for i in range(2) for j in range(3)))
    A2 = scale(CD, [G(2)] * 5)
    refute("scaling: unnormalized per(A) >= per(A o conj A) for A = 4C",
           per_direct(A2).re >= per_direct(hadamard(A2, conjm(A2))).re)
    A0 = scale(CD, [G(1), G(0), G(2), G(1), g(1, 0, 2)])
    check("zero diagonal: D0 C D0 has a zero diagonal entry and zero row, PSD by both tests",
          all(x.zero() for x in A0[1]) and is_psd(A0) and is_psd_minors(A0))
    check("zero diagonal: per(A0) == per(A0 o conj A0) == 0 (equality; log form undefined)",
          per_direct(A0) == 0 and per_direct(hadamard(A0, conjm(A0))) == 0)
    z = g(1, 0, 2) + g(0, 1, 3)
    H0 = [[G(), z], [z.conj(), G(1)]]
    check("zero diagonal: both PSD tests agree on [[0, z], [conj z, 1]]", is_psd(H0) == is_psd_minors(H0))
    refute("zero diagonal: [[0, z], [conj z, 1]] with z != 0 is PSD", is_psd(H0))
    check("zero diagonal: [[0, 0], [0, 1]] is PSD", is_psd([[G(), G()], [G(), G(1)]]))

    print("== switching invariance ==")
    a, b = [g(0, 1), g(3, 4, 5)], [g(5, -12, 13), G(-1), g(8, 15, 17)]
    XS = [[a[i] * XD[i][j] * b[j] for j in range(3)] for i in range(2)]
    YS = [[G(x.abs2()) for x in r] for r in XS]
    check("switching phases are unimodular", all(w.abs2() == 1 for w in a + b))
    check("switching: P, Q and all 4-cycle products are invariant",
          per_block(XS, star(XS)) == P_D and per_block(YS, transpose(YS)) == Q_D and
          per_direct(bip(XS)) == P_D and cycle_phases(XS) == cycle_phases(XD))

    print("== random contractions (LCG seed 12345, quarter-grid scaling) ==")
    rng = LCG(12345)
    shapes = [(1, 1), (1, 3), (2, 2), (2, 3), (3, 2), (3, 3)]
    for r in range(4):
        for k, (n, m) in enumerate(shapes):
            analyze(f"random#{r}.{k} {n}x{m}", random_contraction(rng, n, m, (r + k) % 2 == 1))
    print(f"  {4 * len(shapes)} cases done")

    print("== Cayley unitaries U = (I - K)(I + K)^-1, K skew-Hermitian, and submatrices ==")
    for c in range(4):
        R = [[g(rng.below(3) - 1, rng.below(3) - 1) for _ in range(3)] for _ in range(3)]
        K = [[(R[i][j] - R[j][i].conj()) / 2 for j in range(3)] for i in range(3)]
        U = matmul(matadd(eye(3), K, -1), inverse(matadd(eye(3), K)))
        check(f"cayley#{c}: U U^* == I and det C == 0", matmul(U, star(U)) == eye(3) and det(bip(U)) == 0)
        if nonreal_cycle(U):
            bump("cayley_unitaries_with_nonreal_4cycle")
        analyze(f"cayley#{c} U (3x3)", U)
        analyze(f"cayley#{c} rows 0-1 (2x3)", U[:2])
        analyze(f"cayley#{c} cols 0-1 (3x2)", [row[:2] for row in U])
        analyze(f"cayley#{c} block (2x2)", [row[:2] for row in U[:2]])
    print("  16 cases done")

    print("== replay counts ==")
    for key in sorted(STATS):
        print(f"  {key} = {STATS[key]}")
    print(f"  failed_checks = {len(FAILS)}")
    if MIN_MARGIN:
        print(f"  min certified margin P/(Q*hi) over strict cases ~ {dec(MIN_MARGIN[0])} ({MIN_MARGIN[1]})")
    print(f"  replay digest sha256(label|P|Q|gap) = {DIGEST.hexdigest()[:16]}")
    if FAILS:
        print(f"RESULT: FAIL ({len(FAILS)} failed checks)")
        sys.exit(1)
    print("RESULT: PASS (true claims certified exactly; deliberately false claims refuted)")


if __name__ == "__main__":
    main()
