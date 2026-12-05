#!/usr/bin/env python3
"""Exact clean-room checks for forward substitution and LU panels.

1. For n = 3..9, the last component of y = L^{-1} b (L unit lower triangular,
   b a free last column) equals a sum over increasing paths ending at n.
   Each edge p -> q has weight -L[q][p].
2. Wilkinson-type band: forward substitution, signed paths, a closed-form
   path count and GEPP all agree. Flipping one sign keeps the signed identity
   but breaks the count (negative control).
3. Jacobian of small rectangular GEPP panels: closed form vs. dual numbers.

Standard library only; all arithmetic is exact (int / Fraction).
"""
import random
from fractions import Fraction
from itertools import combinations
from math import comb

N_RANGE = range(3, 10)
TRIALS = 4
rng = random.Random(2026)
tally = {"pass": 0, "fail": 0}


def check(ok):
    tally["pass" if ok else "fail"] += 1
    return ok


# --- forward substitution and the path expansion ---------------------------

def forward_substitution(L, b):
    """Solve L y = b for unit lower triangular L (its diagonal is not read)."""
    y = []
    for i in range(len(b)):
        y.append(b[i] - sum(L[i][j] * y[j] for j in range(i)))
    return y


def substitution_coefficients(L):
    """Coefficient of each b_s in y[n-1]; y is linear in b, so use unit vectors."""
    n = len(L)
    return [forward_substitution(L, [int(i == s) for i in range(n)])[-1] for s in range(n)]


def path_coefficients(L, edge_sign=-1):
    """Coefficient of each b_s as a sum over paths s = p0 < p1 < ... < pk = n-1.

    A path contributes the product of its edge weights, and edge p -> q has
    weight edge_sign * L[q][p]. The correct sign is -1, so a k-edge path
    carries (-1)^k. edge_sign = +1 is a deliberately wrong variant. The empty
    path from n-1 to itself contributes 1.
    """
    last = len(L) - 1
    coeffs = []
    for s in range(last):
        inner = range(s + 1, last)
        total = 0
        for r in range(len(inner) + 1):
            for mid in combinations(inner, r):
                path = (s, *mid, last)
                weight = 1
                for p, q in zip(path, path[1:]):
                    weight *= edge_sign * L[q][p]
                total += weight
        coeffs.append(total)
    coeffs.append(1)
    return coeffs


def random_unit_lower(n):
    """Unit lower triangular matrix with random nonzero rationals of both signs."""
    L = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            L[i][j] = Fraction(rng.choice((-1, 1)) * rng.randint(1, 9), rng.randint(1, 7))
    return L


# --- Wilkinson-type band ----------------------------------------------------

def wilkinson_band(n, w):
    """Unit lower L with -1 on the first w subdiagonals (w = n-1 is Wilkinson's)."""
    return [[1 if i == j else (-1 if 0 < i - j <= w else 0) for j in range(n)]
            for i in range(n)]


def bounded_compositions(m, w):
    """Ordered ways to write m as a sum of parts in 1..w (inclusion-exclusion)."""
    if m == 0:
        return 1
    total = 0
    for k in range(1, m + 1):      # number of parts
        for i in range(k + 1):      # parts forced to exceed w
            top = m - i * w - 1
            if top >= k - 1:
                total += (-1) ** i * comb(k, i) * comb(top, k - 1)
    return total


def gepp_reproduces_band(L, u_nn):
    """Run GEPP on A = L with its last column set to ones.

    Returns True when GEPP (ties go to the first row) swaps no rows, its
    multipliers are L, and its last pivot equals u_nn.
    """
    n = len(L)
    A = [[Fraction(x) for x in row[:-1]] + [Fraction(1)] for row in L]
    perm, packed, _ = gepp_panel(A)
    return (perm == list(range(n))
            and all(packed[i][j] == L[i][j] for i in range(n) for j in range(i))
            and packed[-1][-1] == u_nn)


# --- LU panel and its Jacobian ----------------------------------------------

class Dual:
    """Exact dual number val + der*eps with eps^2 = 0 (one directional derivative)."""
    __slots__ = ("val", "der")

    def __init__(self, val, der=0):
        self.val, self.der = Fraction(val), Fraction(der)

    def __add__(self, o):
        return Dual(self.val + o.val, self.der + o.der)

    def __sub__(self, o):
        return Dual(self.val - o.val, self.der - o.der)

    def __mul__(self, o):
        return Dual(self.val * o.val, self.der * o.val + self.val * o.der)

    def __truediv__(self, o):
        q = self.val / o.val
        return Dual(q, (self.der - q * o.der) / o.val)


def magnitude(x):
    return abs(x.val if isinstance(x, Dual) else x)


def gepp_panel(A):
    """Partial-pivoting LU of an m x k panel (m >= k) of Fractions or Duals.

    Returns (perm, packed, tie). Row i of P A is row perm[i] of A. packed holds
    the multipliers below the diagonal and U on and above it. tie flags an
    exactly tied pivot choice (the first candidate is taken).
    """
    m, k = len(A), len(A[0])
    M = [row[:] for row in A]
    perm = list(range(m))
    tie = False
    for c in range(k):
        sizes = [magnitude(M[r][c]) for r in range(c, m)]
        best = max(sizes)
        tie = tie or sizes.count(best) > 1
        p = c + sizes.index(best)
        M[c], M[p] = M[p], M[c]
        perm[c], perm[p] = perm[p], perm[c]
        for r in range(c + 1, m):
            M[r][c] = M[r][c] / M[c][c]
            for j in range(c + 1, k):
                M[r][j] = M[r][j] - M[r][c] * M[c][j]
    return perm, M, tie


def matmul(X, Y):
    return [[sum((X[i][t] * Y[t][j] for t in range(len(Y))), Fraction(0))
             for j in range(len(Y[0]))] for i in range(len(X))]


def inverse(S):
    """Exact Gauss-Jordan inverse of a nonsingular square matrix."""
    n = len(S)
    W = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)]
         for i, row in enumerate(S)]
    for c in range(n):
        p = next(r for r in range(c, n) if W[r][c] != 0)
        W[c], W[p] = W[p], W[c]
        pivot = W[c][c]
        W[c] = [x / pivot for x in W[c]]
        for r in range(n):
            factor = W[r][c]
            if r != c and factor != 0:
                W[r] = [x - factor * y for x, y in zip(W[r], W[c])]
    return [row[n:] for row in W]


def split_packed(values, k):
    """Unit lower trapezoidal L (m x k) and upper triangular U (k x k)."""
    m = len(values)
    L = [[Fraction(1) if i == j else (values[i][j] if j < i else Fraction(0))
          for j in range(k)] for i in range(m)]
    U = [[values[i][j] if j >= i else Fraction(0) for j in range(k)] for i in range(k)]
    return L, U


def lu_panel_differential(L, U, dPA):
    """Closed-form derivative of the packed panel factors in direction dPA.

    From P A = L U with L = [L1; L2] (L1 square unit lower), U upper and P
    locally constant: X = L1^{-1} dA1 U^{-1}, dL1 = L1 tril(X, -1),
    dU = triu(X) U, dL2 = (dA2 - L2 dU) U^{-1}.
    """
    k = len(U)
    L1, L2, dA1, dA2 = L[:k], L[k:], dPA[:k], dPA[k:]
    U_inv = inverse(U)
    X = matmul(matmul(inverse(L1), dA1), U_inv)
    lower = [[X[i][j] if j < i else Fraction(0) for j in range(k)] for i in range(k)]
    upper = [[X[i][j] if j >= i else Fraction(0) for j in range(k)] for i in range(k)]
    dL1 = matmul(L1, lower)
    dU = matmul(upper, U)
    L2_dU = matmul(L2, dU)
    dL2 = matmul([[a - b for a, b in zip(ra, rb)] for ra, rb in zip(dA2, L2_dU)], U_inv)
    dL = dL1 + dL2
    return [[dL[i][j] if j < i else dU[i][j] for j in range(k)] for i in range(len(L))]


# --- checks -----------------------------------------------------------------

print("1) last component of forward substitution vs. signed increasing paths (free last column)")
for n in N_RANGE:
    match = caught = 0
    for _ in range(TRIALS):
        L = random_unit_lower(n)
        exact = substitution_coefficients(L)
        match += check(path_coefficients(L) == exact)
        # Negative control: the coefficient of b_{n-2} comes from the single
        # edge n-2 -> n-1. With +L it changes sign, because L[n-1][n-2] != 0.
        caught += check(path_coefficients(L, edge_sign=+1) != exact)
    print(f"   n={n}: {match}/{TRIALS} agree; wrong edge sign rejected {caught}/{TRIALS}")

print("2) Wilkinson-type band, last column of ones (last pivot of GEPP)")
for n in N_RANGE:
    c = (n - 2) // 2                     # flip L[c+1][c] from -1 to +1
    agree = still_signed = caught = 0
    for w in range(1, n):                # the last iteration is w = n-1 (Wilkinson)
        ones = [1] * n
        L = wilkinson_band(n, w)
        u_nn = forward_substitution(L, ones)[-1]
        count = sum(bounded_compositions(m, w) for m in range(n))
        agree += check(u_nn == sum(path_coefficients(L)) == count
                       and gepp_reproduces_band(L, u_nn)
                       and (w < n - 1 or u_nn == 2 ** (n - 1)))
        F = [row[:] for row in L]
        F[c + 1][c] = 1
        f_nn = forward_substitution(F, ones)[-1]
        still_signed += check(f_nn == sum(path_coefficients(F))
                              and gepp_reproduces_band(F, f_nn))
        # Negative control: the flipped edge lies on at least one path, and each
        # such path now contributes -1 instead of +1, so f_nn < count.
        caught += check(f_nn != count)
    print(f"   n={n}: {agree}/{n - 1} bandwidths agree, Wilkinson U_nn = {u_nn}; "
          f"flip entry ({c + 2},{c + 1}): signed paths agree {still_signed}/{n - 1}, "
          f"path count rejected {caught}/{n - 1} (Wilkinson {u_nn} -> {f_nn})")

PANELS = [
    [[2, 1, -1], [-6, 3, 2], [4, -2, 5], [1, 7, 3], [-3, 1, 4]],
    [[Fraction(1, 2), 4], [-3, Fraction(2, 3)], [2, -5], [5, 1]],
]

print("3) Jacobian of rectangular GEPP panels: closed form vs. dual numbers")
for A in PANELS:
    m, k = len(A), len(A[0])
    perm, packed, tie = gepp_panel([[Fraction(x) for x in row] for row in A])
    L, U = split_packed(packed, k)
    factor_ok = check(matmul(L, U) == [[Fraction(x) for x in A[i]] for i in perm])
    untied = check(not tie)
    columns = wrong_rows = 0
    for p in range(m):
        for q in range(k):
            E = [[int((i, j) == (p, q)) for j in range(k)] for i in range(m)]
            perm_d, packed_d, _ = gepp_panel([[Dual(A[i][j], E[i][j]) for j in range(k)]
                                              for i in range(m)])
            by_dual = [[x.der for x in row] for row in packed_d]
            closed = lu_panel_differential(L, U, [E[i] for i in perm])
            columns += perm_d == perm and by_dual == closed
            # Negative control: the same formula fed the unpermuted direction.
            wrong_rows += lu_panel_differential(L, U, E) != by_dual
    check(columns == m * k)
    check(wrong_rows > 0)
    print(f"   {m}x{k}, row order {[i + 1 for i in perm]}: PA = LU {factor_ok}, "
          f"untied pivots {untied}; {columns}/{m * k} Jacobian columns agree; "
          f"ignoring P rejected in {wrong_rows}/{m * k} directions")

total = tally["pass"] + tally["fail"]
print(f"\n{tally['pass']}/{total} checks passed")
raise SystemExit(0 if tally["fail"] == 0 else 1)
