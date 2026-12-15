"""Verify primitive Macaulay ranks for the three integral coefficient flags.

Only the stored coefficients and row/column selections are input. In particular
the generator search, lattice reduction, and choice of pivots are not trusted.
See README.md for the lifting argument and the connection with the Lean tests.
"""

import json
import os
import sys
from functools import cache
from math import comb, gcd, prod
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import numpy as np
from flint import fmpz_mat


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


@cache
def standard(n, d, j):
    """Lexicographic exponent tuples of sum j with each entry in [0,d)."""
    if j < 0 or j > n * (d - 1):
        return ()
    if n == 0:
        return ((),)
    return tuple((i,) + tail for i in range(d) for tail in standard(n - 1, d, j - i))


def monomials(n, j):
    if n == 1:
        yield (j,)
        return
    for i in range(j+1):
        for tail in monomials(n-1, j-i):
            yield (i,) + tail


def dim(n, j):
    return comb(j + n - 1, n - 1)


def raw(n, d, r, j):
    return sum((-1)**i * comb(r, i) * dim(n, j - d*i) for i in range(j//d + 1))


def expected_tests(n, d):
    """Independently regenerate the triples in Plans.lean, in file order."""
    tests = []
    for j in range(d, n * (d - 1) + 2):
        # The first prefix longer than n whose prediction vanishes in degree j.
        z = next(r for r in range(n + 1, dim(n, d) + 1)
                 if any(raw(n, d, r, i) <= 0 for i in range(d, j + 1)))
        # An exact zero at the first truncation serves both purposes.
        exact = raw(n, d, z, j) == 0 and all(raw(n, d, z, i) > 0 for i in range(d, j))
        p = z if exact else z - 1
        require(all(raw(n, d, p, i) >= 0 for i in range(j + 1)), "negative endpoint")
        require(any(raw(n, d, p+1, i) <= 0 for i in range(j + 1)), "no truncation")
        tests.append([p, j, raw(n, d, p, j)])
        if not any(r <= p + 1 and b == 0 for r, _, b in tests):
            tests.append([p + 1, j, 0])
    require(tests[-1] == [n, n*(d-1)+1, 0], "wrong last endpoint")
    return tests


def read_forms(n, d, data):
    basis = standard(n, d, d)
    require(len(data) == len(basis) == dim(n, d) - n, "wrong flag length")
    forms = []
    for terms in data:
        form = {}
        for i, c in terms:
            require(type(i) is int and 0 <= i < len(basis), "bad exponent index")
            require(type(c) is int and c != 0 and basis[i] not in form, "invalid term")
            form[basis[i]] = c
        forms.append(form)
    return forms


def columns(n, d, forms, s, j, row_index):
    """Multiplication by the first s extra forms, modulo the pure powers."""
    for f in forms[:s]:
        for u in standard(n, d, j-d):
            column = {}
            for v, c in f.items():
                w = tuple(a+b for a, b in zip(u, v, strict=True))
                if w in row_index:
                    column[row_index[w]] = c
            yield column


def invertible_mod_two(supports):
    pivots = {}
    for supp in supports:
        row = sum(1 << i for i in supp)
        while row:
            k = row.bit_length() - 1
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
        require(row != 0, "minor singular modulo two")


def check_hadamard(B, supports, D):
    """Certify |det B| < 2D with an integral triangular change of columns."""
    m = len(supports)
    scale = 1 << 22
    # Floating point only proposes T. Any triangular T passing the exact
    # checks below proves the bound, regardless of how it was found.
    R = np.linalg.qr(B, mode="r")
    T = np.triu(np.rint(np.linalg.inv(R) * np.diag(R) * scale)).astype(np.int64)
    require(not np.tril(T, -1).any() and np.all(T.diagonal() == scale), "bad triangular T")
    # B is 0/1. Each row of BT is a sum of at most m rows of T. Take extrema
    # as Python ints *before* taking absolute values or multiplying.
    require(m * max(abs(int(T.min())), abs(int(T.max()))) < 2**63, "row sum overflow")
    U = np.zeros_like(T)
    for i, supp in enumerate(supports):
        U[i] = T[supp].sum(axis=0, dtype=np.int64)
    require(m * max(abs(int(U.min())), abs(int(U.max())))**2 < 2**63, "norm overflow")
    norms = (U * U).sum(axis=0, dtype=np.int64)
    require(prod(map(int, norms)) < (2 * D * scale**m)**2, "insufficient determinant bound")


def check_primitive(supports, b):
    """Certify that [B | b] has maximal minors with gcd 1."""
    m = len(supports)
    invertible_mod_two(supports)
    B = np.zeros((m, m), dtype=np.int64)
    M = fmpz_mat(m, m)
    for i, supp in enumerate(supports):
        B[i, supp] = 1
        for k in supp:
            M[i, k] = 1
    # The solver only finds a candidate relation. Check it in Python integers.
    v, denom = M.solve(fmpz_mat(m, 1, b)).numer_denom()
    x, D = list(map(int, v)), int(denom)
    require(D > 0 and gcd(D, *x) == 1, "relation is not primitive")
    for i, supp in enumerate(supports):
        require(sum(x[k] for k in supp) == D * b[i], "incorrect relation")
    # Cramer's rule gives D | det B. Nonsingularity and the strict bound
    # now force |det B| = D, with replacement determinants equal to ±x_i.
    check_hadamard(B, supports, D)


def check_square(A, m):
    M = fmpz_mat(m, m)
    for k, column in enumerate(A):
        for i, c in column.items():
            M[i, k] = c
    Y, denom = M.inv().numer_denom()
    require(denom == 1 and (M * Y).is_one(), "square block is not unimodular")


def indices(L, size):
    require(all(type(i) is int and 0 <= i < size for i in L), "index outside block")
    require(L == sorted(set(L)), "indices must be sorted and distinct")
    return set(L)


@cache
def check_pivots(n, d, j):
    """Build the identity block and check the complementary zero block."""
    # The first n forms are x_i^d. Each of these columns has one coefficient
    # equal to one, at the row computed below. Use the first eligible i.
    seen = set(standard(n, d, j))
    for u in monomials(n, j-d):
        for i in range(n):
            w = u[:i] + (u[i] + d,) + u[i+1:]
            require(w not in seen, "overlapping power pivot")
            seen.add(w)
            if u[i] >= d:
                break
    require(len(seen) == dim(n, j), "missing power pivot")


def check_block(n, d, forms, test):
    r, j, bound, *selection = test
    s = r - n
    rows = {w: i for i, w in enumerate(standard(n, d, j))}
    a = len(rows)
    require(0 <= s <= len(forms) and d <= j and 0 <= bound <= a, "invalid test")
    # Each nonstandard row has its own unit column x^u * x_i^d. Adjoining
    # those dim(n,j)-a pivots lifts every reduced m-minor to a full minor.
    check_pivots(n, d, j)
    m = a - bound
    if s == 0:
        require(m == 0 and not selection, "bad pure-power test")
        return "pure"
    A = list(columns(n, d, forms, s, j, rows))
    if m == a == len(A):
        require(not selection, "unexpected square selection")
        check_square(A, m)
        return "square"

    # B is a selected submatrix, transposed if adding a combination of rows.
    require(all(c == 1 for col in A for c in col.values()), "expected a binary block")
    omit_r, omit_c, more = selection
    skip_r = indices(omit_r, a)
    skip_c = indices(omit_c, len(A))
    ir = {i: k for k, i in enumerate(sorted(set(range(a)) - skip_r))}
    ic = {i: k for k, i in enumerate(sorted(set(range(len(A))) - skip_c))}
    require(len(ir) == len(ic) == m > 0, "incorrect minor size")
    transpose = bool(skip_r)
    extras = indices(more, a if transpose else len(A))
    require(extras and extras <= (skip_r if transpose else skip_c), "bad extra vectors")
    supports = [[] for _ in range(m)]
    b = [0] * m
    for k, col in enumerate(A):
        for i in col:
            if k in ic and i in ir:
                x, y = (ic[k], ir[i]) if transpose else (ir[i], ic[k])
                supports[x].append(y)
            elif transpose and k in ic and i in extras:
                b[ic[k]] += 1
            elif not transpose and i in ir and k in extras:
                b[ir[i]] += 1
    check_primitive(supports, b)
    return "rectangular"


def verify(path, n, d):
    record = json.loads(Path(path).read_text(encoding="utf-8"))
    require((record["n"], record["d"]) == (n, d), "wrong family")
    forms = read_forms(n, d, record["forms"])
    tests = record["tests"]
    require(all(all(type(i) is int for i in t[:3]) for t in tests) and
            [t[:3] for t in tests] == expected_tests(n, d), "incorrect test list")
    kinds = []
    for test in tests:
        kind = check_block(n, d, forms, test)
        kinds.append(kind)
        print(f"verified {n=} {d=} r={test[0]} j={test[1]} bound={test[2]} {kind}", flush=True)
    print(f"{n=} {d=} verified {len(tests)} tests, {kinds.count('pure')} pure, "
          f"{kinds.count('square')} square, {kinds.count('rectangular')} rectangular")


if __name__ == "__main__":
    try:
        verify(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
    except ValueError as exc:
        print(f"rejected: {exc}")
        sys.exit(1)
