#!/usr/bin/env python3
"""
Exact clean-room audit of a normalized combinatorial Pfaffian (Euler density)
for an algebraic curvature tensor on Euclidean R^6.

Setting.  R^6 has the orthonormal basis e1, e2, e3, f1, f2, f3 (indices 0..5),
split into the orthogonal triples A = (e1, e2, e3) and B = (f1, f2, f3).  For
i < j let w_ij = e_i^e_j + f_i^f_j and

    R(x,y,z,t) = r (<x,z><y,t> - <x,t><y,z>)
               + sum_w [2 w(x,y) w(z,t) + w(x,z) w(y,t) - w(x,t) w(y,z)].

Sectional curvature is K(x,y) = R(x,y,x,y) / |x^y|^2.  The curvature forms are
Omega_ij = sum_{k<l} R_ijkl dx_k^dx_l, and the Euler density is the volume
coefficient of
    Pf(Omega) = (1/(2^3 3!)) sum_s sgn(s) Omega_{s1s2}^Omega_{s3s4}^Omega_{s5s6}.
The unit round tensor gives 15. Pf/15 is the ratio to the round value;
the Gauss-Bonnet Euler scalar itself is Pf/(2 pi)^3.

Claims audited (exact rational arithmetic, standard library only):
  * Pf = 15 r^3 + 54 r^2 + 99 r - 24; at r = 1/5 it is -48/25 (normalized
    -16/125), while K >= r > 0 on every plane.
  * Positive control (w_ij = e_i^e_j - f_i^f_j): Pf = 15 r^3 + 54 r^2 + 99 r + 24.
  * Negative controls: dropping the Bianchi projection, flipping the sign of
    the cross term, and dropping the reordering sign of the wedge are detected.
Each check prints one line; the exit status is 1 if any check fails.
"""

import itertools
import math
import random
import sys
from collections import Counter
from fractions import Fraction

DIM = 6
E = (0, 1, 2)  # e1, e2, e3
F = (3, 4, 5)  # f1, f2, f3
LABELS = ("e1", "e2", "e3", "f1", "f2", "f3")
VOL = tuple(range(DIM))
PAIRS = list(itertools.combinations(range(DIM), 2))
PAIR_INDEX = {p: k for k, p in enumerate(PAIRS)}
ALL4 = list(itertools.product(range(DIM), repeat=4))
ZERO, ONE = Fraction(0), Fraction(1)
R0 = Fraction(1, 5)

HAND_MAIN = [Fraction(-24), Fraction(99), Fraction(54), Fraction(15)]
HAND_FLIP = [Fraction(24), Fraction(99), Fraction(54), Fraction(15)]
HAND_UNPROJ = [Fraction(0), Fraction(108), Fraction(54), Fraction(15)]

FAILURES = []
COUNT = [0]


def check(label, ok, detail=""):
    COUNT[0] += 1
    print(("  [ok]   " if ok else "  [FAIL] ") + label + (f"  [{detail}]" if detail else ""))
    if not ok:
        FAILURES.append(label)


# Polynomials
def poly_mul(p, q):
    out = [ZERO] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return out


def poly_eval(p, x):
    return sum((c * x ** k for k, c in enumerate(p)), ZERO)


def poly_str(p):
    parts = []
    for k in range(len(p) - 1, -1, -1):
        if p[k]:
            parts.append(f"{p[k]}" + ("" if k == 0 else " r" if k == 1 else f" r^{k}"))
    return (" + ".join(parts) or "0").replace("+ -", "- ")


def interpolate(points):
    """Ascending coefficients of the Lagrange interpolant through (x, y) points."""
    n = len(points)
    coeffs = [ZERO] * n
    for i, (xi, yi) in enumerate(points):
        basis, denom = [ONE], ONE
        for j, (xj, _) in enumerate(points):
            if j != i:
                basis = poly_mul(basis, [-xj, ONE])
                denom *= xi - xj
        for k in range(n):
            coeffs[k] += yi * basis[k] / denom
    return coeffs


# Exterior algebra
def permutation_sign(seq):
    """Sign of the permutation sorting seq increasingly; 0 if an entry repeats."""
    seq = list(seq)
    if len(set(seq)) != len(seq):
        return 0
    sign = 1
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                sign = -sign
    return sign


def wedge(alpha, beta, signed=True):
    """Exterior product; a form is {increasing index tuple: coefficient}.

    signed=False drops the reordering sign; it exists only as a negative control.
    """
    out = {}
    for ka, ca in alpha.items():
        for kb, cb in beta.items():
            sign = permutation_sign(ka + kb)
            if sign == 0:
                continue
            key = tuple(sorted(ka + kb))
            out[key] = out.get(key, ZERO) + (sign if signed else 1) * ca * cb
    return {k: v for k, v in out.items() if v}


def form(*terms):
    """Form from terms (coefficient, i, j, ...) meaning coefficient * x_i^x_j^..."""
    out = {}
    for coef, *idx in terms:
        sign = permutation_sign(idx)
        if sign:
            key = tuple(sorted(idx))
            out[key] = out.get(key, ZERO) + sign * Fraction(coef)
    return {k: v for k, v in out.items() if v}


def scale(c, f):
    return {k: c * v for k, v in f.items() if c * v}


def form_str(f):
    parts = []
    for k in sorted(f):
        name = "^".join(LABELS[i] for i in k)
        c = f[k]
        parts.append(name if c == 1 else f"-{name}" if c == -1 else f"{c} {name}")
    return " + ".join(parts).replace("+ -", "- ")


def random_form(rng, degree, terms=4):
    out = {}
    for _ in range(terms):
        key = tuple(sorted(rng.sample(range(DIM), degree)))
        out[key] = out.get(key, ZERO) + Fraction(rng.choice((-3, -2, -1, 1, 2, 3)), rng.randint(1, 3))
    return {k: v for k, v in out.items() if v}


# Tensors
def tensor(entry):
    """Sparse 4-tensor {(x,y,z,t): value} on the orthonormal basis."""
    out = {}
    for idx in ALL4:
        v = entry(*idx)
        if v:
            out[idx] = Fraction(v)
    return out


def combo(*terms):
    """Linear combination sum c * T of sparse tensors."""
    out = {}
    for c, T in terms:
        for k, v in T.items():
            out[k] = out.get(k, ZERO) + c * v
    return {k: v for k, v in out.items() if v}


def kron(a, b):
    return 1 if a == b else 0


ROUND = tensor(lambda x, y, z, t: kron(x, z) * kron(y, t) - kron(x, t) * kron(y, z))


def w_matrices(f_sign):
    """Skew matrices w[a][b] = w(x_a, x_b) of w_ij = e_i^e_j + f_sign f_i^f_j, i < j."""
    mats = []
    for i, j in itertools.combinations(range(3), 2):
        m = [[0] * DIM for _ in range(DIM)]
        for a, b, c in ((E[i], E[j], 1), (F[i], F[j], f_sign)):
            m[a][b] += c
            m[b][a] -= c
        mats.append(m)
    return mats


def matrix_to_form(m):
    return {p: Fraction(m[p[0]][p[1]]) for p in PAIRS if m[p[0]][p[1]]}


def w_part(ws, variant="projected"):
    """The w-dependent part of R; the other variants are controls."""
    def entry(x, y, z, t):
        total = 0
        for w in ws:
            if variant == "projected":
                total += 2 * w[x][y] * w[z][t] + w[x][z] * w[y][t] - w[x][t] * w[y][z]
            elif variant == "unprojected":
                total += 3 * w[x][y] * w[z][t]
            elif variant == "cross_sign_flipped":
                total += 2 * w[x][y] * w[z][t] - w[x][z] * w[y][t] + w[x][t] * w[y][z]
            else:
                raise ValueError(variant)
        return total
    return tensor(entry)


def bianchi_map(T):
    def g(k):
        return T.get(k, ZERO)
    return tensor(lambda x, y, z, t: (g((x, y, z, t)) + g((y, z, x, t)) + g((z, x, y, t))) / 3)


def four_form_tensor(f4):
    """Totally antisymmetric 4-tensor given by a 4-form (determinant convention)."""
    def entry(a, b, c, d):
        return permutation_sign((a, b, c, d)) * f4.get(tuple(sorted((a, b, c, d))), ZERO)
    return tensor(entry)


def symmetries(T):
    def g(k):
        return T.get(k, ZERO)
    return {
        "skew in (x,y)": all(g((x, y, z, t)) == -g((y, x, z, t)) for x, y, z, t in ALL4),
        "skew in (z,t)": all(g((x, y, z, t)) == -g((x, y, t, z)) for x, y, z, t in ALL4),
        "pair symmetry": all(g((x, y, z, t)) == g((z, t, x, y)) for x, y, z, t in ALL4),
        "first Bianchi": all(g((x, y, z, t)) + g((y, z, x, t)) + g((z, x, y, t)) == 0
                             for x, y, z, t in ALL4),
    }


def invariants(T):
    def g(k):
        return T.get(k, ZERO)
    scal = sum((g((a, b, a, b)) for a in range(DIM) for b in range(DIM)), ZERO)
    ric = [[sum((g((a, b, c, b)) for b in range(DIM)), ZERO) for c in range(DIM)] for a in range(DIM)]
    ric_sq = sum((v * v for row in ric for v in row), ZERO)
    norm_sq = sum((v * v for v in T.values()), ZERO)
    return scal, ric, ric_sq, norm_sq


# Pfaffians
def matchings(items):
    if not items:
        yield ()
        return
    first, rest = items[0], items[1:]
    for k, partner in enumerate(rest):
        for tail in matchings(rest[:k] + rest[k + 1:]):
            yield ((first, partner),) + tail


MATCHINGS = [(permutation_sign(sum(m, ())), m) for m in matchings(tuple(range(DIM)))]
ORDERED = [(s, tuple(PAIR_INDEX[p] for p in order))
           for s, m in MATCHINGS for order in itertools.permutations(m)]


def curvature_forms(T):
    return {(i, j): {p: T[(i, j) + p] for p in PAIRS if T.get((i, j) + p)}
            for i in range(DIM) for j in range(DIM)}


def pf_matchings(T, signed=True):
    """Volume coefficient of Pf(Omega) as a signed sum over the 15 perfect matchings."""
    omega = curvature_forms(T)
    total = ZERO
    for sign, m in MATCHINGS:
        piece = {(): ONE}
        for pair in m:
            piece = wedge(piece, omega[pair], signed)
        total += sign * piece.get(VOL, ZERO)
    return total


def pf_permutations(T):
    """Volume coefficient of Pf(Omega) from the defining sum over S_6."""
    omega = curvature_forms(T)
    cache, total = {}, ZERO
    for perm in itertools.permutations(range(DIM)):
        p1, p2, p3 = perm[0:2], perm[2:4], perm[4:6]
        if (p1, p2) not in cache:
            cache[(p1, p2)] = wedge(omega[p1], omega[p2])
        total += permutation_sign(perm) * wedge(cache[(p1, p2)], omega[p3]).get(VOL, ZERO)
    return total / (2 ** 3 * math.factorial(3))


def operator(T):
    """Matrix of T on Lambda^2 in the orthonormal basis x_i^x_j, i < j."""
    return [[T.get(p + q, ZERO) for q in PAIRS] for p in PAIRS]


def pf_cubic_operator(A, B):
    """Ascending coefficients of Pf(r A + B), without wedges, from
    Pf = (1/384) sum_{s,p in S_6} sgn s sgn p prod_k R_{s(2k-1)s(2k)p(2k-1)p(2k)}
       = (1/6) sum over ordered matchings M, M' of sgn M sgn M' prod_k R_{M_k M'_k}."""
    MA, MB = operator(A), operator(B)
    coeffs = [ZERO] * 4
    for s1, m1 in ORDERED:
        for s2, m2 in ORDERED:
            poly = [Fraction(s1 * s2)]
            for a, b in zip(m1, m2):
                c0, c1 = MB[a][b], MA[a][b]
                if not (c0 or c1):
                    break
                poly = poly_mul(poly, [c0, c1])
            else:
                for k, c in enumerate(poly):
                    coeffs[k] += c
    return [c / 6 for c in coeffs]


def pf_cubic_interpolated(part, nodes=(0, 1, 2, 3)):
    """Cubic of Pf(r round + part) through exact wedge evaluations at four nodes."""
    pts = [(Fraction(x), pf_matchings(combo((Fraction(x), ROUND), (ONE, part)))) for x in nodes]
    return interpolate(pts)


# Spectral derivation
def spectral_basis(f_sign):
    """Hand-derived orthogonal eigen-2-forms of the w-part, with claimed eigenvalues."""
    basis = []
    for i, j in itertools.combinations(range(3), 2):
        ei, ej, fi, fj = E[i], E[j], F[i], F[j]
        basis.append((form((1, ei, ej), (1, fi, fj)), 5 if f_sign > 0 else 1))
        basis.append((form((1, ei, ej), (-1, fi, fj)), 1 if f_sign > 0 else 5))
        basis.append((form((1, ei, fj), (-1, ej, fi)), f_sign))
        basis.append((form((1, ei, fj), (1, ej, fi)), -f_sign))
    basis.append((form((1, E[0], F[0]), (1, E[1], F[1]), (1, E[2], F[2])), 2 * f_sign))
    basis.append((form((1, E[0], F[0]), (-1, E[1], F[1])), -f_sign))
    basis.append((form((1, E[0], F[0]), (1, E[1], F[1]), (-2, E[2], F[2])), -f_sign))
    return basis


def to_vector(f):
    return [f.get(p, ZERO) for p in PAIRS]


def eigen_ok(M, f, lam):
    v = to_vector(f)
    image = [sum((v[a] * M[a][b] for a in range(len(PAIRS))), ZERO) for b in range(len(PAIRS))]
    return image == [lam * x for x in v]


def orthogonal_basis(basis):
    vecs = [to_vector(f) for f, _ in basis]
    if len(vecs) != len(PAIRS) or any(not any(v) for v in vecs):
        return False
    return all(sum((a * b for a, b in zip(vecs[i], vecs[j])), ZERO) == 0
               for i in range(len(vecs)) for j in range(i + 1, len(vecs)))


def pf_cubic_spectrum(basis):
    """Pf(r + S) = (1/6) sum_{m,n,p} (r+l_m)(r+l_n)(r+l_p) vol(phi_m^phi_n^phi_p)^2
    for an orthonormal eigenbasis phi of S (here orthogonal, normalized on the fly)."""
    norms = [sum((c * c for c in f.values()), ZERO) for f, _ in basis]
    coeffs = [ZERO] * 4
    n = len(basis)
    for a in range(n):
        for b in range(n):
            ab = wedge(basis[a][0], basis[b][0])
            if not ab:
                continue
            for c in range(n):
                tau = wedge(ab, basis[c][0]).get(VOL, ZERO)
                if tau:
                    weight = tau * tau / (norms[a] * norms[b] * norms[c])
                    la, lb, lc = basis[a][1], basis[b][1], basis[c][1]
                    sym = (la * lb * lc, la * lb + lb * lc + lc * la, la + lb + lc, 1)
                    for k in range(4):
                        coeffs[k] += weight * sym[k]
    return [c / 6 for c in coeffs]


# Geometry
def evaluate(T, x, y, z, t):
    return sum((v * x[a] * y[b] * z[c] * t[d] for (a, b, c, d), v in T.items()), ZERO)


def w_eval(w, x, y):
    return sum((w[a][b] * x[a] * y[b] for a in range(DIM) for b in range(DIM)), ZERO)


def determinant(rows):
    m = [[Fraction(v) for v in row] for row in rows]
    n, det = len(m), ONE
    for col in range(n):
        pivot = next((r for r in range(col, n) if m[r][col]), None)
        if pivot is None:
            return ZERO
        if pivot != col:
            m[col], m[pivot] = m[pivot], m[col]
            det = -det
        det *= m[col][col]
        for r in range(col + 1, n):
            factor = m[r][col] / m[col][col]
            if factor:
                for k in range(col, n):
                    m[r][k] -= factor * m[col][k]
    return det


def gram_det(vectors):
    return determinant([[sum((a * b for a, b in zip(u, v)), ZERO) for v in vectors] for u in vectors])


def sectional_form(T):
    """Orbit sums under a<->c, b<->d: equal iff R(x,y,x,y) agree as polynomials."""
    def g(k):
        return T.get(k, ZERO)
    return {(a, b, c, d): g((a, b, c, d)) + g((c, b, a, d)) + g((a, d, c, b)) + g((c, d, a, b))
            for a, b, c, d in ALL4}


def random_vector(rng):
    return [Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(DIM)]


def unit(i):
    return [ONE if k == i else ZERO for k in range(DIM)]


# Main
def main():
    rng = random.Random(1729)
    ws, ws_flip = w_matrices(+1), w_matrices(-1)
    S = w_part(ws)
    S_flip = w_part(ws_flip)
    S_unproj = w_part(ws, "unprojected")
    S_flip_unproj = w_part(ws_flip, "unprojected")
    S_sign = w_part(ws, "cross_sign_flipped")

    def at(r, part):
        return combo((r, ROUND), (ONE, part))

    print("1. Exterior algebra (wedge routine)")
    vol = {(): ONE}
    for i in range(DIM):
        vol = wedge(vol, {(i,): ONE})
    check("e1^e2^e3^f1^f2^f3 is the unit volume form", vol == {VOL: ONE})
    check("e2^e1 = -e1^e2", wedge({(1,): ONE}, {(0,): ONE}) == {(0, 1): -ONE})
    a, b = random_form(rng, 1), random_form(rng, 1)
    p1, p2, p3 = random_form(rng, 2), random_form(rng, 2), random_form(rng, 2)
    check("1-forms anticommute and square to zero",
          wedge(a, b) == scale(-1, wedge(b, a)) and wedge(a, a) == {})
    check("2-forms commute with 1-forms and with 2-forms",
          wedge(a, p1) == wedge(p1, a) and wedge(p1, p2) == wedge(p2, p1))
    check("associativity on random forms",
          wedge(wedge(a, p1), p2) == wedge(a, wedge(p1, p2))
          and wedge(wedge(p1, p2), p3) == wedge(p1, wedge(p2, p3)))
    sigma = form((1, 0, 1), (1, 2, 3))
    check("(e1^e2 + e3^f1)^2 = 2 e1^e2^e3^f1", wedge(sigma, sigma) == {(0, 1, 2, 3): Fraction(2)})

    print("2. Algebraic curvature identities and the Bianchi projection")
    for name, T in (("round", ROUND), ("R at r=1/5", at(R0, S)),
                    ("flipped-f control at r=1/5", at(R0, S_flip))):
        for prop, ok in symmetries(T).items():
            check(f"{name}: {prop}", ok)
    for w in ws:
        wf = matrix_to_form(w)
        T = tensor(lambda x, y, z, t: w[x][y] * w[z][t])
        bT = bianchi_map(T)
        check(f"w = {form_str(wf)}: its term is 3 (T - b(T)) with T = w(x,y)w(z,t)",
              w_part([w]) == combo((3, T), (-3, bT)))
        check(f"w = {form_str(wf)}: b(T) = (1/6) w^w (wedge routine)",
              bT == combo((Fraction(1, 6), four_form_tensor(wedge(wf, wf)))))
    check("unprojected - projected = (1/2) sum_w w^w (a 4-form)",
          combo((ONE, S_unproj), (-ONE, S))
          == combo(*[(Fraction(1, 2), four_form_tensor(wedge(matrix_to_form(w), matrix_to_form(w))))
                     for w in ws]))

    print("3. Uniform round normalization")
    check("6!/(2^3 3!) = 15", Fraction(math.factorial(6), 2 ** 3 * math.factorial(3)) == 15)
    for c in (ONE, Fraction(2), Fraction(1, 3), -ONE):
        val = pf_matchings(combo((c, ROUND)))
        check(f"wedge Pf of ({c}) * round = 15 c^3", val == 15 * c ** 3, f"{val}")
    check("full S_6 definition gives 15 for the unit round tensor", pf_permutations(ROUND) == 15)
    check("operator formula gives Pf(r * round) = 15 r^3", pf_cubic_operator(ROUND, {}) == [0, 0, 0, 15])
    gamma_ratio = Fraction(5, 2) * Fraction(3, 2) * Fraction(1, 2)  # Gamma(7/2)/sqrt(pi)
    vol_s6 = 2 / gamma_ratio  # vol(S^6) / pi^3
    chi = 15 * vol_s6 / 8  # divide by (2 pi)^3 = 8 pi^3
    check("Gauss-Bonnet on unit S^6: 15 vol(S^6) / (2 pi)^3 = 2", vol_s6 == Fraction(16, 15) and chi == 2)

    print("4. Euler density of R = r round + S, w_ij = e_i^e_j + f_i^f_j")
    cubic_wedge = pf_cubic_interpolated(S)
    cubic_op = pf_cubic_operator(ROUND, S)
    basis = spectral_basis(+1)
    M = operator(S)
    check("hand-derived eigen-2-forms satisfy S phi = lambda phi", all(eigen_ok(M, f, l) for f, l in basis))
    check("they form an orthogonal basis of Lambda^2 R^6", orthogonal_basis(basis))
    spectrum = Counter(l for _, l in basis)
    check("spectrum of S on Lambda^2: 5 (x3), 1 (x6), 2 (x1), -1 (x5)",
          spectrum == Counter({5: 3, 1: 6, 2: 1, -1: 5}))
    check("spectral route normalizes the round case to 15",
          pf_cubic_spectrum([(f, 0) for f, _ in basis]) == [0, 0, 0, 15])
    cubic_spec = pf_cubic_spectrum(basis)
    scal, ric, ric_sq, norm_sq = invariants(S)
    check("invariants of S: scal = 36, Ric = 6 g, |S|^2 = 360",
          scal == 36 and norm_sq == 360
          and all(ric[i][j] == (6 if i == j else 0) for i in range(DIM) for j in range(DIM)))
    cubic_inv = [cubic_wedge[0], (norm_sq - 4 * ric_sq + scal ** 2) / 8, Fraction(3, 2) * scal, Fraction(15)]
    check("wedge interpolation = operator (eps-eps) formula", cubic_wedge == cubic_op, poly_str(cubic_wedge))
    check("spectral formula = operator formula", cubic_spec == cubic_op, poly_str(cubic_spec))
    check("invariant formula 15 r^3 + (3s/2) r^2 + (|S|^2 - 4|Ric|^2 + s^2)/8 r + Pf(S)",
          cubic_inv == cubic_op, poly_str(cubic_inv))
    check("hand-derived cubic 15 r^3 + 54 r^2 + 99 r - 24", cubic_op == HAND_MAIN)
    ok = all(pf_matchings(at(x, S)) == poly_eval(cubic_op, x) for x in (-ONE, Fraction(7, 2), R0))
    check("direct wedge values at r = -1, 7/2, 1/5 lie on the cubic", ok)
    pf_main = pf_matchings(at(R0, S))
    check("full S_6 definition agrees at r = 1/5", pf_permutations(at(R0, S)) == pf_main)
    check("Euler density at r = 1/5 is -48/25 < 0 (normalized -16/125)",
          pf_main == Fraction(-48, 25) and pf_main / 15 == Fraction(-16, 125), f"{pf_main}")
    check("Pf < 0 exactly on 0 < r < r0 for one r0 in (1/5, 1/4)",
          cubic_op[0] < 0 and all(c > 0 for c in cubic_op[1:])
          and poly_eval(cubic_op, Fraction(1, 4)) > 0 and poly_eval(cubic_op, R0) < 0)

    print("5. Positive sectional curvature (Gram-determinant argument)")
    check("R(x,y,x,y) = r Gram(x,y) + 3 sum_w w(x,y)^2 as polynomials",
          sectional_form(S) == sectional_form(S_unproj))
    R5 = at(R0, S)
    ok = True
    for _ in range(12):
        x, y = random_vector(rng), random_vector(rng)
        G = gram_det([x, y])
        lagrange_identity = sum(((x[i] * y[j] - x[j] * y[i]) ** 2 for i, j in PAIRS), ZERO)
        lhs = evaluate(R5, x, y, x, y)
        rhs = R0 * G + 3 * sum((w_eval(w, x, y) ** 2 for w in ws), ZERO)
        ok = ok and G == lagrange_identity and G > 0 and lhs == rhs and lhs >= R0 * G
    check("sampled planes: identity holds, Gram = |x^y|^2 > 0, K >= r", ok)
    check("K(e1, f2) = 1/5, so min K = r = 1/5 > 0", evaluate(R5, unit(0), unit(4), unit(0), unit(4)) == R0)
    x = random_vector(rng)
    y = [3 * c for c in x]
    check("dependent pair (x, 3x): Gram = 0, R(x,y,x,y) = 0, every w(x,y) = 0",
          gram_det([x, y]) == 0 and evaluate(R5, x, y, x, y) == 0 and all(w_eval(w, x, y) == 0 for w in ws))
    u, v = random_vector(rng), random_vector(rng)
    check("dependent triple (u, v, 2u - 5v): Gram determinant = 0",
          gram_det([u, v, [2 * s - 5 * t for s, t in zip(u, v)]]) == 0)
    e1e2 = [s + t for s, t in zip(unit(0), unit(1))]
    e2e3 = [s + t for s, t in zip(unit(1), unit(2))]
    check("independent triple (e1, e1+e2, e2+e3): Gram determinant = 1", gram_det([unit(0), e1e2, e2e3]) == 1)

    print("6. Positive control: w_ij = e_i^e_j - f_i^f_j")
    basis_flip = spectral_basis(-1)
    M_flip = operator(S_flip)
    check("eigen-2-forms: spectrum 5 (x3), 1 (x6), -2 (x1), -1 (x3), 1 (x2)",
          all(eigen_ok(M_flip, f, l) for f, l in basis_flip) and orthogonal_basis(basis_flip))
    cubic_flip_op = pf_cubic_operator(ROUND, S_flip)
    check("wedge interpolation = operator = spectral",
          pf_cubic_interpolated(S_flip) == cubic_flip_op == pf_cubic_spectrum(basis_flip),
          poly_str(cubic_flip_op))
    check("hand-derived cubic 15 r^3 + 54 r^2 + 99 r + 24 (positive for r >= 0)",
          cubic_flip_op == HAND_FLIP)
    pf_flip = pf_matchings(at(R0, S_flip))
    check("Euler density at r = 1/5 is +1152/25 > 0", pf_flip == Fraction(1152, 25), f"{pf_flip}")
    check("same sectional identity, so K >= r > 0 here too",
          sectional_form(S_flip) == sectional_form(S_flip_unproj))

    print("7. Negative controls")
    sym_unproj = symmetries(at(R0, S_unproj))
    check("unprojected 3 w(x,y)w(z,t): skew and pair symmetries still hold",
          sym_unproj["skew in (x,y)"] and sym_unproj["skew in (z,t)"] and sym_unproj["pair symmetry"])
    check("unprojected: first Bianchi failure is detected", not sym_unproj["first Bianchi"])
    cubic_unproj = pf_cubic_operator(ROUND, S_unproj)
    pf_unproj = pf_matchings(at(R0, S_unproj))
    check("unprojected: Pf = 15 r^3 + 54 r^2 + 108 r, value +597/25 at r = 1/5",
          cubic_unproj == HAND_UNPROJ and pf_unproj == Fraction(597, 25), poly_str(cubic_unproj))
    sym_sign = symmetries(at(R0, S_sign))
    check("cross-term sign flipped: skew and pair symmetries still hold",
          sym_sign["skew in (x,y)"] and sym_sign["skew in (z,t)"] and sym_sign["pair symmetry"])
    check("cross-term sign flipped: first Bianchi failure is detected", not sym_sign["first Bianchi"])
    check("cross-term sign flipped: cubic differs from the audited one",
          pf_cubic_operator(ROUND, S_sign) != cubic_op)
    unsigned_round = pf_matchings(ROUND, signed=False)
    check("wedge without reordering signs breaks the round normalization",
          unsigned_round != 15, f"gives {unsigned_round}")

    print("Summary")
    print(f"  Euler density   Pf(r)  = {poly_str(cubic_op)}")
    print(f"  normalized      Pf/15  = {poly_str([c / 15 for c in cubic_op])}")
    print(f"  at r = 1/5      Pf = {pf_main}, Pf/15 = {pf_main / 15}, min sectional curvature = {R0}")
    print(f"  control (f-block sign flipped): Pf(r) = {poly_str(cubic_flip_op)}")
    if FAILURES:
        print(f"{len(FAILURES)} of {COUNT[0]} checks FAILED")
        return 1
    print(f"all {COUNT[0]} checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
