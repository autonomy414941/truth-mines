#!/usr/bin/env python3
"""Independent exact check: for |A| <= 6, A weakly tiles Z_N if and only if A tiles Z_N.

Definitions (A is a set of residues mod N with 0 in A):
  * A weakly tiles Z_N if some y: Z_N -> [0, oo) has y(0) = 1 and
    sum_{a in A} y(n - a) = 1 for every n.
  * A tiles Z_N if some C has every n written uniquely as a + c (a in A, c in C).

Standard library only, exact integer / rational arithmetic only, no `assert`
(every check raises CheckFailure).  Run as

    python3 -E -B -O independent.py [--max-n N] [...]

Overview of what is decided and how
-----------------------------------
Tiling: exact-cover backtracking with bitmasks (the lowest uncovered residue
must be covered by some translate A + t with t = n - a), memoised on the set of
covered residues.  A found tiling C is re-verified by counting representations.

Weak tiling: a linear feasibility problem { y >= 0 : y(0) = 1, 1_A * y = 1 }.
It is decided by an exact Phase-I simplex (Bland's rule, so it terminates)
working on integer rows (fraction-free pivoting), and every answer comes with a
certificate that is re-checked independently in exact arithmetic:
  feasible   -> an explicit y, checked against all N convolution equations;
  infeasible -> a Farkas vector f with f^T M >= 0 and f^T b < 0, in integers.

Three formulations of the weak-tiling problem are used and must agree:
  (W1) the class-function reduction of A's own equations (primary, every A);
  (W2) the unreduced LP in all N unknowns y(m) (every A with N <= --full-lp-max-n);
  (W3) the Fourier form of the class-function problem, built from Ramanujan
       sums and the cyclotomic divisors of A(X) (every A).

Reduction of the LP to class functions (used by W1 and W3)
----------------------------------------------------------
Let F_A = { y >= 0 : y(0) = 1, 1_A * y = 1 }.  Write y^(xi) = sum_m y(m) w^(-m xi)
with w = exp(2 pi i / N).  Taking Fourier transforms, 1_A * y = 1 holds iff
    y^(0) = N/|A|   and   y^(xi) = 0 for every xi != 0 with A(w^xi) != 0,
where A(X) = sum_{a in A} X^a.  For a unit u of Z_N put (y o u)(m) = y(u m).
Then (y o u)^(xi) = y^(u^-1 xi), and A(w^(u^-1 xi)) is the image of A(w^xi)
under the Galois automorphism w -> w^(u^-1) of Q(w), so it vanishes iff
A(w^xi) does.  Hence y in F_A implies y o u in F_A (y o u >= 0 and
(y o u)(0) = y(0) = 1 are clear).  F_A is convex, so the average of y o u over
all units u is again in F_A, and that average is constant on each class
{ m : gcd(m, N) = d }.  Therefore A weakly tiles Z_N iff a class function
y(m) = z_{gcd(m,N)} (z_N = y(0) = 1, z_d >= 0) satisfies the equations.
  W1 substitutes this form into A's own N equations: unknowns z_d for the
     proper divisors d of N, row n has coefficient #{a : gcd(n - a, N) = d}
     and right-hand side 1 - [n in A].
  W3 writes the same conditions in Fourier space.  For xi with gcd(xi, N) = e,
     y^(xi) = 1 + sum_d z_d c_{N/d}(e) with the integer Ramanujan sum c_q, and
     A(w^xi) = 0 iff Phi_{N/e}(X) divides A(X).  So W3 depends on A only through
     |A| and S(A) = { s | N, s > 1 : Phi_s divides A(X) }.
The reduction is used only in the "infeasible" direction: every feasible
answer is expanded to a full y and checked against A's own equations, and
every W1 infeasibility certificate is checked against A's own equations
aggregated over the classes.  The reduction itself is cross-checked by W2 on
small N, and on every N by the fact that each found tiling C (whose y = 1_C
is a non-class weak tiling) must also be found feasible by W1 and W3.

Symmetry reduction of the sets A
--------------------------------
Both properties are invariant under A -> u (A - x) with u a unit and x in A:
  * if 1_A * y = 1 then 1_{A+t} * y = 1 (same y, the equations are shifted),
    and 1_{uA} * (y o u^-1) = 1 with (y o u^-1)(0) = y(0) = 1;
  * if A + C = Z_N uniquely then (A + t) + C and uA + uC are tilings.
Only the lexicographically smallest sorted image among { sort(u (A - x)) } is
processed.  Its second element is g = min over differences d of gcd(d, N)
(the units act transitively on residues of a given gcd, and the least residue
with gcd g is g itself), so g | N, every difference has gcd >= g, and only
images that send some difference with gcd g to g compete.  Each orbit of
sets containing 0 has phi(N) |A| / |Stab| members, where |Stab| counts pairs
(x, u) with u (A - x) = A.  Checked on every N and size: the weights sum to
C(N-1, |A|-1).  On N <= --brute-max-n every set containing 0 is processed
directly and must give the same answers as its representative.
"""

import argparse
import random
import sys
import time
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, lcm


class CheckFailure(Exception):
    pass


CHECK_COUNT = [0]


def check(cond, what):
    if not cond:
        raise CheckFailure(what)
    CHECK_COUNT[0] += 1


# ---------------------------------------------------------------------------
# Exact LP feasibility: is { x >= 0 : M x = b } nonempty?  (M, b integer)
# ---------------------------------------------------------------------------

def _normalize(row):
    g = gcd(*row)
    if g > 1:
        return [v // g for v in row]
    return row


def lp_feasible(M, b, n):
    """Phase-I simplex with Bland's rule on a fraction-free integer tableau.

    Tableau rows are kept as integer vectors; each row stands for itself times
    an unknown positive factor, which changes neither ratios within a row nor
    signs.  Returns (True, x) with x a list of Fractions, or (False, f) with f
    a list of ints such that f^T M >= 0 componentwise and f^T b < 0.
    """
    m = len(M)
    if m == 0:
        return True, [Fraction(0)] * n
    signs = [1 if bi >= 0 else -1 for bi in b]
    rows = []
    for i in range(m):
        s = signs[i]
        r = [s * v for v in M[i]]
        r.extend([0] * m)
        r.append(s * b[i])
        r[n + i] = 1
        rows.append(r)
    width = n + m + 1
    basis = [n + i for i in range(m)]
    # Reduced-cost row for the cost vector c = (0,...,0, 1,...,1 | rhs 0).
    obj = [-sum(r[j] for r in rows) for j in range(width)]
    for i in range(m):
        obj[n + i] += 1
    ncols = n + m
    while True:
        enter = -1
        for j in range(ncols):
            if obj[j] < 0:
                enter = j
                break
        if enter < 0:
            break
        leave = -1
        for i in range(m):
            a = rows[i][enter]
            if a > 0:
                if leave < 0:
                    leave = i
                else:
                    lb = rows[leave]
                    lhs = rows[i][-1] * lb[enter]
                    rhs = lb[-1] * a
                    if lhs < rhs or (lhs == rhs and basis[i] < basis[leave]):
                        leave = i
        if leave < 0:
            raise CheckFailure("phase I objective unbounded below, impossible")
        pr = rows[leave]
        p = pr[enter]
        for i in range(m):
            if i != leave:
                r = rows[i]
                q = r[enter]
                if q:
                    rows[i] = _normalize([p * x - q * y for x, y in zip(r, pr)])
        q = obj[enter]
        if q:
            obj = [p * x - q * y for x, y in zip(obj, pr)]
            if any(obj):
                obj = _normalize(obj)
        basis[leave] = enter
    # obj[-1] = -(positive factor) * (sum of artificial variables) <= 0.
    if obj[-1] == 0:
        x = [Fraction(0)] * n
        for i in range(m):
            j = basis[i]
            if j < n:
                x[j] = Fraction(rows[i][-1], rows[i][j])
        return True, x
    # Simplex multipliers w = c_B B^-1; the artificial block of the tableau is B^-1.
    w = [Fraction(0)] * m
    for i in range(m):
        j = basis[i]
        if j >= n:
            r = rows[i]
            d = r[j]
            for kk in range(m):
                if r[n + kk]:
                    w[kk] += Fraction(r[n + kk], d)
    f = [-signs[kk] * w[kk] for kk in range(m)]
    den = 1
    for v in f:
        den = lcm(den, v.denominator)
    return False, [int(v * den) for v in f]


def is_solution(M, b, x, n):
    if len(x) != n or any(v < 0 for v in x):
        return False
    for Mi, bi in zip(M, b):
        if sum(Mi[j] * x[j] for j in range(n) if Mi[j]) != bi:
            return False
    return True


def is_farkas(M, b, f, n):
    if len(f) != len(M) or any(type(v) is not int for v in f):
        return False
    for j in range(n):
        if sum(f[i] * M[i][j] for i in range(len(M))) < 0:
            return False
    return sum(fi * bi for fi, bi in zip(f, b)) < 0


def solve_checked(M, b, n, what):
    feasible, wit = lp_feasible(M, b, n)
    if feasible:
        check(is_solution(M, b, wit, n), what + ": returned point is not a solution")
    else:
        check(is_farkas(M, b, wit, n), what + ": returned Farkas vector is invalid")
    return feasible, wit


# ---------------------------------------------------------------------------
# Number theory for Z_N
# ---------------------------------------------------------------------------

def mobius(n):
    res, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            res = -res
        p += 1
    return -res if n > 1 else res


def euler_phi(n):
    return sum(1 for u in range(1, n + 1) if gcd(u, n) == 1)


def ramanujan(q, n):
    """c_q(n) = sum_{d | gcd(q, n)} mu(q/d) d (an integer)."""
    g = gcd(q, n)
    return sum(mobius(q // d) * d for d in range(1, g + 1) if g % d == 0)


_CYCLO = {}


def cyclotomic(s):
    """Coefficients (low to high) of Phi_s, by exact division of X^s - 1."""
    if s in _CYCLO:
        return _CYCLO[s]
    num = [-1] + [0] * (s - 1) + [1]
    for d in range(1, s):
        if s % d == 0:
            den = cyclotomic(d)
            quot = [0] * (len(num) - len(den) + 1)
            rem = num[:]
            for i in range(len(quot) - 1, -1, -1):
                c = rem[i + len(den) - 1]  # den is monic
                quot[i] = c
                if c:
                    for j, dj in enumerate(den):
                        rem[i + j] -= c * dj
            check(not any(rem), "cyclotomic division leaves a remainder")
            num = quot
    _CYCLO[s] = num
    return num


class Cyclic:
    """Tables for Z_N."""

    def __init__(self, N):
        self.N = N
        self.units = [u for u in range(1, N) if gcd(u, N) == 1]
        self.phi = len(self.units)
        self.G = [gcd(d, N) for d in range(N)]  # G[0] = N
        # Classes of nonzero residues, indexed by the proper divisors of N.
        self.divs = [d for d in range(1, N) if N % d == 0]
        index = {d: i for i, d in enumerate(self.divs)}
        self.cls = [-1] + [index[self.G[m]] for m in range(1, N)]
        # solve[d] = units u with u d = gcd(d, N) (mod N).
        self.solve = [None] + [[u for u in self.units if u * d % N == self.G[d]]
                               for d in range(1, N)]
        # Ramanujan sums c_{N/d}(e) for d, e proper divisors, checked against
        # sum_{t | q} c_t(n) = q [q | n], which determines c_q by induction on q.
        for q in range(1, N + 1):
            if N % q == 0:
                for e in range(N):
                    total = sum(ramanujan(t, e) for t in range(1, q + 1) if q % t == 0)
                    check(total == (q if e % q == 0 else 0), "Ramanujan sum identity")
        self.ram = {(d, e): ramanujan(N // d, e) for d in self.divs for e in self.divs}
        # X^j mod Phi_s for s | N, s > 1, as coefficient tuples.
        self.red = {}
        for s in range(2, N + 1):
            if N % s:
                continue
            P = cyclotomic(s)
            deg = len(P) - 1
            vecs, cur = [], [1] + [0] * (deg - 1)
            for _ in range(s):
                vecs.append(tuple(cur))
                top = cur[-1]
                cur = [0] + cur[:-1]
                if top:
                    cur = [c - top * P[i] for i, c in enumerate(cur)]
            check(vecs[0] == tuple(cur), "X^s = 1 mod Phi_s")
            self.red[s] = vecs


# ---------------------------------------------------------------------------
# Orbit representatives of sets containing 0
# ---------------------------------------------------------------------------

def canon_stab(cy, A, g):
    """0 if some image u (A - x) sorts below A, else the stabiliser size."""
    N, G, solve = cy.N, cy.G, cy.solve
    stab = 0
    for x in A:
        for y in A:
            if y != x:
                d = (y - x) % N
                if G[d] == g:
                    for u in solve[d]:
                        img = tuple(sorted([u * (m - x) % N for m in A]))
                        if img < A:
                            return 0
                        if img == A:
                            stab += 1
    return stab


def canonical_reps(cy, k):
    """List of (A, weight): weight = number of sets containing 0 in A's orbit."""
    N, G = cy.N, cy.G
    out = []

    def emit(A, g):
        stab = canon_stab(cy, A, g)
        if stab:
            check(cy.phi * k % stab == 0, "orbit weight is an integer")
            out.append((A, cy.phi * k // stab))

    for g in cy.divs:
        if k == 2:
            emit((0, g), g)
            continue
        cands = [e for e in range(g + 1, N) if G[e] >= g and G[e - g] >= g]
        if g == 1:
            for rest in combinations(cands, k - 2):
                emit((0, 1) + rest, 1)
            continue
        cur = [0, g]

        def rec(cs):
            need = k - len(cur)
            for i in range(len(cs) - need + 1):
                e = cs[i]
                cur.append(e)
                if need == 1:
                    emit(tuple(cur), g)
                else:
                    rec([f for f in cs[i + 1:] if G[f - e] >= g])
                cur.pop()

        rec(cands)
    check(sum(w for _, w in out) == comb(N - 1, k - 1),
          "orbit weights sum to C(N-1, k-1) for N=%d k=%d" % (N, k))
    return out


def brute_canonical(cy, A):
    N = cy.N
    return min(tuple(sorted([u * (m - x) % N for m in A])) for x in A for u in cy.units)


# ---------------------------------------------------------------------------
# Tiling
# ---------------------------------------------------------------------------

def tiling_dfs(N, A):
    """A tiling complement C (sorted, 0 in C) or None."""
    k = len(A)
    if N % k:
        return None
    full = (1 << N) - 1
    masks = []
    for t in range(N):
        mk = 0
        for a in A:
            mk |= 1 << ((a + t) % N)
        masks.append(mk)
    failed = set()
    chosen = [0]

    def dfs(covered):
        if covered == full:
            return True
        if covered in failed:
            return False
        n = ((~covered) & (covered + 1)).bit_length() - 1
        for a in A:
            t = (n - a) % N
            mt = masks[t]
            if not mt & covered:
                chosen.append(t)
                if dfs(covered | mt):
                    return True
                chosen.pop()
        failed.add(covered)
        return False

    return sorted(chosen) if dfs(masks[0]) else None


def is_tiling(N, A, C):
    if 0 not in C:
        return False
    cnt = [0] * N
    for a in A:
        for c in C:
            cnt[(a + c) % N] += 1
    return all(v == 1 for v in cnt)


def tiles_brute(N, A):
    k = len(A)
    if N % k:
        return False
    return any(is_tiling(N, A, (0,) + C) for C in combinations(range(1, N), N // k - 1))


# ---------------------------------------------------------------------------
# Weak tiling
# ---------------------------------------------------------------------------

def is_weak_tiling(N, A, y):
    if len(y) != N or y[0] != 1 or any(v < 0 for v in y):
        return False
    return all(sum(y[(n - a) % N] for a in A) == 1 for n in range(N))


def expand_class(cy, z):
    return [Fraction(1)] + [Fraction(z[cy.cls[m]]) for m in range(1, cy.N)]


def is_class_certificate(cy, A, F):
    """F proves that no class function y >= 0 with y(0) = 1 solves 1_A * y = 1.

    For such y, sum_n F(n) (1_A * y)(n) = sum_m y(m) h(m) with
    h(m) = sum_a F(m + a).  With the equations this gives
    sum_n F(n) - h(0) = sum_d z_d H_d, H_d = sum_{gcd(m,N)=d} h(m), m != 0.
    So H_d >= 0 for all d and sum_n F(n) - h(0) < 0 is a contradiction.
    """
    N = cy.N
    if len(F) != N or any(type(v) is not int for v in F):
        return False
    H = [0] * len(cy.divs)
    for m in range(1, N):
        H[cy.cls[m]] += sum(F[(m + a) % N] for a in A)
    if any(v < 0 for v in H):
        return False
    return sum(F) - sum(F[a] for a in A) < 0


def independent_rows(rows):
    """Indices of a maximal linearly independent subset of the given rows."""
    width = len(rows[0])
    echelon, chosen = [], []
    for idx, r in enumerate(rows):
        v = list(r)
        for pc, e in echelon:
            c = v[pc]
            if c:
                a = e[pc]
                v = [a * x - c * y for x, y in zip(v, e)]
        pc = next((j for j in range(width) if v[j]), -1)
        if pc >= 0:
            echelon.append((pc, _normalize(v)))
            chosen.append(idx)
            if len(chosen) == width:
                break
    return chosen


def weak_class_direct(cy, A):
    """W1: class-function reduction of A's own equations."""
    N, cls, V = cy.N, cy.cls, len(cy.divs)
    first = {}
    for n in range(N):
        row = [0] * (V + 1)
        rhs = 1
        for a in A:
            m = (n - a) % N
            if m:
                row[cls[m]] += 1
            else:
                rhs -= 1
        row[V] = rhs
        t = tuple(row)
        if t not in first:
            first[t] = n
    distinct = list(first)
    # Every augmented row is a combination of the chosen ones, so the chosen
    # equations have the same solution set as all N equations.
    chosen = independent_rows(distinct)
    M = [list(distinct[i][:V]) for i in chosen]
    b = [distinct[i][V] for i in chosen]
    feasible, wit = solve_checked(M, b, V, "W1 N=%d A=%s" % (N, A))
    if feasible:
        y = expand_class(cy, wit)
        check(is_weak_tiling(N, A, y), "W1 solution fails A's equations")
        return True
    F = [0] * N
    for i, fi in zip(chosen, wit):
        F[first[distinct[i]]] = fi
    check(is_class_certificate(cy, A, F), "W1 certificate fails A's equations")
    return False


def weak_full(N, A):
    """W2: unreduced LP in the N unknowns y(0..N-1)."""
    M = [[0] * N for _ in range(N + 1)]
    b = [1] * (N + 1)
    M[0][0] = 1
    for n in range(N):
        for a in A:
            M[n + 1][(n - a) % N] += 1
    feasible, wit = solve_checked(M, b, N, "W2 N=%d A=%s" % (N, A))
    if feasible:
        check(is_weak_tiling(N, A, wit), "W2 solution fails A's equations")
    return feasible, wit


def cyclotomic_divisors(cy, A):
    """S(A) = { s | N, s > 1 : Phi_s divides A(X) }."""
    S = []
    for s, vecs in cy.red.items():
        acc = [0] * len(vecs[0])
        for a in A:
            for i, c in enumerate(vecs[a % s]):
                acc[i] += c
        if not any(acc):
            S.append(s)
    return frozenset(S)


def weak_fourier(cy, k, S):
    """W3: Fourier form of the class-function problem.  Returns (feasible, z)."""
    N, divs = cy.N, cy.divs
    M, b = [], []
    for e in divs:  # frequency class gcd(xi, N) = e, xi != 0
        if N // e not in S:  # A(w^xi) != 0, so y^(xi) = 0
            M.append([cy.ram[(d, e)] for d in divs])
            b.append(-1)
    # y^(0) = N/k, times k.
    M.append([k * euler_phi(N // d) for d in divs])
    b.append(N - k)
    return solve_checked(M, b, len(divs), "W3 N=%d k=%d S=%s" % (N, k, sorted(S)))


# ---------------------------------------------------------------------------
# Comparison over all orbit representatives
# ---------------------------------------------------------------------------

class Tally:
    def __init__(self):
        self.reps = self.sets = 0
        self.tile_reps = self.tile_sets = 0
        self.nonweak_reps = self.nonweak_sets = 0
        self.weak_nontile = []  # disagreements


def decide_rep(cy, A, fourier_cache, full_max_n):
    N, k = cy.N, len(A)
    C = tiling_dfs(N, A)
    tiles = C is not None
    if tiles:
        check(is_tiling(N, A, C), "found tiling is not a tiling")
        y = [Fraction(1 if m in C else 0) for m in range(N)]
        check(is_weak_tiling(N, A, y), "indicator of a tiling is a weak tiling")
    w1 = weak_class_direct(cy, A)
    S = cyclotomic_divisors(cy, A)
    key = (k, S)
    if key not in fourier_cache:
        fourier_cache[key] = weak_fourier(cy, k, S)
    w3, z = fourier_cache[key]
    if w3:
        check(is_weak_tiling(N, A, expand_class(cy, z)), "W3 solution fails A's equations")
    check(w1 == w3, "W1 and W3 disagree at N=%d A=%s" % (N, A))
    if N <= full_max_n:
        w2, _ = weak_full(N, A)
        check(w2 == w1, "W2 and W1 disagree at N=%d A=%s" % (N, A))
    if tiles:
        check(w1, "a tile is reported not to weakly tile at N=%d A=%s" % (N, A))
    return tiles, w1


def run_sizes(N_max, sizes, full_max_n, brute_max_n, verbose, label):
    tallies = {k: Tally() for k in sizes}
    for N in range(2, N_max + 1):
        t0 = time.time()
        cy = Cyclic(N)
        fourier_cache = {}
        per_n = []
        for k in sizes:
            if k > N:
                continue
            tal = tallies[k]
            results = {}
            reps = canonical_reps(cy, k)
            for A, w in reps:
                tiles, weak = decide_rep(cy, A, fourier_cache, full_max_n)
                results[A] = (tiles, weak, w)
                tal.reps += 1
                tal.sets += w
                if tiles:
                    tal.tile_reps += 1
                    tal.tile_sets += w
                if not weak:
                    tal.nonweak_reps += 1
                    tal.nonweak_sets += w
                if weak and not tiles:
                    tal.weak_nontile.append((N, A))
                    print("%s DISAGREEMENT: A=%s in Z_%d weakly tiles but does not tile"
                          % (label, A, N), flush=True)
            if N <= brute_max_n:
                brute_check(cy, k, results, full_max_n)
            per_n.append("|A|=%d: %d orb, %d tile, %d nonweak" % (
                k, len(reps), sum(1 for r in results.values() if r[0]),
                sum(1 for r in results.values() if not r[1])))
        if verbose:
            print("  %s N=%d (%.2fs) %s" % (label, N, time.time() - t0, "; ".join(per_n)),
                  flush=True)
    return tallies


def brute_check(cy, k, results, full_max_n):
    """Process every set containing 0 and compare with its representative."""
    N = cy.N
    seen = {}
    for rest in combinations(range(1, N), k - 1):
        A = (0,) + rest
        rep = brute_canonical(cy, A)
        check(rep in results, "brute-force canonical form is among the representatives")
        seen[rep] = seen.get(rep, 0) + 1
        tiles_r, weak_r, _ = results[rep]
        C = tiling_dfs(N, A)
        check((C is not None) == tiles_r, "tiling is constant on the orbit of %s" % (rep,))
        check(tiles_brute(N, A) == tiles_r, "brute-force tiling agrees for %s" % (A,))
        check(weak_class_direct(cy, A) == weak_r, "weak tiling is constant on the orbit of %s" % (rep,))
        if N <= full_max_n:
            check(weak_full(N, A)[0] == weak_r, "W2 is constant on the orbit of %s" % (rep,))
    check(set(seen) == set(results), "every representative is a brute-force canonical form")
    for rep, cnt in seen.items():
        check(cnt == results[rep][2], "orbit weight of %s matches brute force" % (rep,))


# ---------------------------------------------------------------------------
# Controls
# ---------------------------------------------------------------------------

def controls():
    # LP solver: a deliberately infeasible system whose equalities are consistent
    # (x1 - x2 = 1, x1 + x2 = 0 forces x2 = -1/2) and a feasible one.
    feas, f = solve_checked([[1, -1], [1, 1]], [1, 0], 2, "control infeasible LP")
    check(not feas, "x1 - x2 = 1, x1 + x2 = 0, x >= 0 is infeasible")
    feas, x = solve_checked([[1, -1], [1, 1]], [1, 3], 2, "control feasible LP")
    check(feas and x == [2, 1], "x1 - x2 = 1, x1 + x2 = 3 has the solution (2, 1)")
    feas, _ = solve_checked([[1, 1, 1]], [-1], 3, "control sign LP")
    check(not feas, "x1 + x2 + x3 = -1, x >= 0 is infeasible")
    feas, _ = solve_checked([[1, 2], [2, 4]], [1, 3], 2, "control inconsistent LP")
    check(not feas, "inconsistent equalities are infeasible")
    # Negative controls for the certificate checkers themselves.
    check(not is_solution([[1, -1], [1, 1]], [1, 3], [Fraction(1), Fraction(0)], 2),
          "is_solution rejects a wrong point")
    check(not is_solution([[1, 1]], [0], [Fraction(1), Fraction(-1)], 2),
          "is_solution rejects a negative point")
    check(not is_farkas([[1, -1], [1, 1]], [1, 3], [1, 0], 2),
          "is_farkas rejects a non-certificate")
    # Random systems: planted solutions must be found; every answer is certified.
    rng = random.Random(20261205)
    planted = decided_infeasible = 0
    for trial in range(400):
        m, n = rng.randint(1, 5), rng.randint(1, 6)
        M = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(m)]
        if trial % 2 == 0:
            x0 = [rng.randint(0, 2) for _ in range(n)]
            b = [sum(r[j] * x0[j] for j in range(n)) for r in M]
            feas, _ = solve_checked(M, b, n, "random planted LP")
            check(feas, "a planted nonnegative solution is found")
            planted += 1
        else:
            b = [rng.randint(-4, 4) for _ in range(m)]
            feas, _ = solve_checked(M, b, n, "random LP")
            decided_infeasible += not feas
    check(decided_infeasible > 0, "random LPs include certified infeasible ones")

    def all_methods(N, A):
        cy = Cyclic(N)
        w1 = weak_class_direct(cy, A)
        w2, y2 = weak_full(N, A)
        w3, _ = weak_fourier(cy, len(A), cyclotomic_divisors(cy, A))
        C = tiling_dfs(N, A)
        return w1, w2, w3, y2, C

    # {0,1,2} tiles Z_3; its only weak tiling is y = (1, 0, 0).
    w1, w2, w3, y2, C = all_methods(3, (0, 1, 2))
    check(w1 and w2 and w3 and C == [0], "{0,1,2} tiles and weakly tiles Z_3")
    check(y2 == [1, 0, 0], "the full LP finds the weak tiling y = (1, 0, 0) of {0,1,2} in Z_3")
    # {0,1,3} in Z_7 (3 does not divide 7) and in Z_6 (3 divides 6): neither.
    for N in (7, 6):
        w1, w2, w3, _, C = all_methods(N, (0, 1, 3))
        check(not (w1 or w2 or w3) and C is None, "{0,1,3} neither tiles nor weakly tiles Z_%d" % N)
    # {0,1} in Z_3: no weak tiling ({0,1} in Z_4 tiles with C = {0,2}).
    w1, w2, w3, _, C = all_methods(3, (0, 1))
    check(not (w1 or w2 or w3) and C is None, "{0,1} does not weakly tile Z_3")
    w1, w2, w3, y2, C = all_methods(4, (0, 1))
    check(w1 and w2 and w3 and C == [0, 2] and y2 == [1, 0, 1, 0], "{0,1} tiles Z_4, y = 1_{0,2}")
    # {0,1,4,5} tiles Z_8 with C = {0,2}; the known weak tiling y = 1_C passes.
    w1, w2, w3, _, C = all_methods(8, (0, 1, 4, 5))
    check(w1 and w2 and w3 and C is not None, "{0,1,4,5} tiles and weakly tiles Z_8")
    check(is_weak_tiling(8, (0, 1, 4, 5), [1, 0, 1, 0, 0, 0, 0, 0]), "1_{0,2} is a weak tiling")
    # Negative controls for the tiling and weak-tiling checkers.
    check(not is_weak_tiling(4, (0, 1), [Fraction(1, 2)] * 4), "y = 1/2 violates y(0) = 1")
    check(not is_weak_tiling(4, (0, 1), [1, 0, 0, 0]), "y = delta_0 is not a weak tiling of Z_4")
    check(not is_weak_tiling(4, (0, 1), [1, 0, 1, -1]), "negative y is rejected")
    check(not is_tiling(4, (0, 1), [0, 1]), "{0,1} + {0,1} is not a tiling of Z_4")
    check(not is_class_certificate(Cyclic(4), (0, 1), [0, 0, 0, 0]), "zero vector is no certificate")
    # A set inside a proper subgroup: {0,2} lies in {0,2,4}, which 2 does not divide.
    C = tiling_dfs(6, (0, 2))
    check(C is None, "{0,2} does not tile Z_6 (it tiles only cosets of a size-3 subgroup)")
    check(not weak_class_direct(Cyclic(6), (0, 2)), "{0,2} does not weakly tile Z_6")


# ---------------------------------------------------------------------------

def print_table(tallies, title):
    print(title)
    print("  %4s %9s %12s %10s %12s %12s %14s %10s" % (
        "|A|", "orbits", "sets(0inA)", "tile:orb", "tile:sets",
        "nonweak:orb", "nonweak:sets", "weak!tile"))
    for k, t in sorted(tallies.items()):
        check(t.tile_reps + t.nonweak_reps + len(t.weak_nontile) == t.reps,
              "every representative is a tile, a non-weak tile, or a disagreement")
        print("  %4d %9d %12d %10d %12d %12d %14d %10d" % (
            k, t.reps, t.sets, t.tile_reps, t.tile_sets,
            t.nonweak_reps, t.nonweak_sets, len(t.weak_nontile)))


def main(argv):
    ap = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    ap.add_argument("--max-n", type=int, default=40, help="largest N for |A| = 2..6")
    ap.add_argument("--full-lp-max-n", type=int, default=16,
                    help="largest N for the unreduced LP cross-check on every representative")
    ap.add_argument("--brute-max-n", type=int, default=12,
                    help="largest N for processing every set containing 0 directly")
    ap.add_argument("--evidence-max-n", type=int, default=20,
                    help="largest N for the |A| = 7, 8 evidence run (0 skips it)")
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args(argv)

    t_start = time.time()
    controls()
    print("controls passed (%d checks)" % CHECK_COUNT[0], flush=True)

    t0 = time.time()
    tallies = run_sizes(args.max_n, (2, 3, 4, 5, 6), args.full_lp_max_n,
                        args.brute_max_n, args.verbose, "theorem")
    t_theorem = time.time() - t0
    print_table(tallies, "Theorem check, 2 <= |A| <= 6, 2 <= N <= %d (%.1fs; unreduced LP on "
                "N <= %d; every set on N <= %d):" % (args.max_n, t_theorem,
                                                     args.full_lp_max_n, args.brute_max_n))
    disagreements = [d for t in tallies.values() for d in t.weak_nontile]

    if args.evidence_max_n >= 7:
        t0 = time.time()
        ev = run_sizes(args.evidence_max_n, (7, 8), args.full_lp_max_n,
                       min(args.brute_max_n, args.evidence_max_n), args.verbose, "evidence")
        print_table(ev, "Evidence only (not part of the theorem), |A| = 7, 8, 7 <= N <= %d (%.1fs):"
                    % (args.evidence_max_n, time.time() - t0))
        ev_dis = [d for t in ev.values() for d in t.weak_nontile]
        if ev_dis:
            print("  evidence: sets that weakly tile but do not tile:")
            for N, A in ev_dis:
                print("    Z_%d  A=%s" % (N, A))
        else:
            print("  evidence: weak tiling and tiling agree on every set")

    if disagreements:
        for N, A in disagreements:
            print("COUNTEREXAMPLE: A=%s weakly tiles Z_%d but does not tile it" % (A, N))
        raise CheckFailure("weak tiling and tiling disagree on %d orbit(s)" % len(disagreements))

    print("passed %d checks: |A| <= 6 weakly tiles Z_N iff it tiles, for all N <= %d (%.1fs total)"
          % (CHECK_COUNT[0], args.max_n, time.time() - t_start))


if __name__ == "__main__":
    main(sys.argv[1:])
