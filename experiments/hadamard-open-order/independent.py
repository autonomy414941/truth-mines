#!/usr/bin/env python3
"""Independent verifier for the audit in audit.md.

Subject: a real Hadamard matrix H of order n = 2396 = 4 * 599 and a
cyclic subgroup P of order 599 of Aut(H), where Aut(H) is the group of pairs
(A, B) of signed permutation matrices with A H = H B.

Standard library only (Python >= 3.8).  Written from first principles without
access to the primary implementation or its data files.

Sections (each maps to a claim in audit.md):
  arith  arithmetic primitives and controls (Jacobi odd four-squares count)
  i      fixed-point lemma, Sylow arithmetic, orbit-quotient identity on real
         Hadamard matrices (Paley I, Williamson)
  ii     normalizer of a semiregular cyclic group (brute force), full N(P) of a
         Williamson matrix of order 20, kernel and compatibility checks
  iii    affine-map orbit structure mod 599, row-sum obstruction for 13 and 23,
         analogue on a Williamson matrix of order 44 (ell = 5)
  iv     classification of 4x4 odd integer Q with Q Q^T = 2396 I up to signed
         row and column permutations; two-sided stabilizers and their types
  concl  Q8 x C2, its quotient by the global sign, subgroups containing it

Usage:
  python3 independent.py               # everything (about a minute on one core)
  python3 independent.py --quick       # skip the order-20 full-normalizer scan
  python3 independent.py --only iv     # one section
  python3 independent.py --table       # also print the 50-class table

Exit status is 0 iff every check passed.  Lines tagged NEG are negative
controls: they assert that a test rejects, or fails to force, something.

Mathematical sources used (standard results, cited for attribution):
  * Jacobi's four-square theorem, odd form: the number of ordered signed
    representations of 8k+4 as a sum of four odd squares is 16*sigma(2k+1).
    Checked numerically below rather than assumed.
  * Hamilton quaternions; left/right multiplication matrices L(a), R(a).
  * R.E.A.C. Paley (1933), type I construction for q = 3 mod 4 prime.
  * J. Williamson (1944), the Williamson array with symmetric circulants.
  * Sylow's theorems; the classification of groups of order 8.
"""

import argparse
import itertools
import math
import sys
import time
from collections import Counter

N = 2396
PR = 599

RESULTS = []


def check(label, cond, detail=""):
    ok = bool(cond)
    RESULTS.append((label, ok))
    tail = f"  [{detail}]" if detail else ""
    print(("  PASS  " if ok else "  FAIL  ") + label + tail)
    return ok


# ---------------------------------------------------------------- arithmetic

def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factorize(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisor_sum(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


def mult_order(a, p):
    a %= p
    if a == 0:
        raise ValueError("not a unit")
    k, x = 1, a
    while x != 1:
        x = x * a % p
        k += 1
    return k


def v_p_factorial(n, p):
    s, q = 0, p
    while q <= n:
        s += n // q
        q *= p
    return s


def odd_vectors(n, k=4):
    """All integer k-vectors with every entry odd and squared norm n."""
    m = math.isqrt(n)
    odds = [x for x in range(-m, m + 1) if x % 2 != 0]
    out = []

    def rec(prefix, rem, left):
        if left == 1:
            r = math.isqrt(rem)
            if r * r == rem and r % 2 == 1:
                out.append(prefix + (r,))
                out.append(prefix + (-r,))
            return
        for x in odds:
            s = x * x
            if s <= rem - (left - 1):
                rec(prefix + (x,), rem - s, left - 1)

    if n >= k:
        rec((), n, k)
    return out


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


# ---------------------------------------------------------------- 4x4 algebra

def matmul(A, B):
    return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(len(B)))
                       for j in range(len(B[0]))) for i in range(len(A)))


def transpose(A):
    return tuple(zip(*A))


def identity(k):
    return tuple(tuple(1 if i == j else 0 for j in range(k)) for i in range(k))


def scalar(c, k):
    return tuple(tuple(c if i == j else 0 for j in range(k)) for i in range(k))


def is_signed_perm(M):
    k = len(M)
    for i in range(k):
        if sorted(abs(x) for x in M[i]) != [0] * (k - 1) + [1]:
            return False
    for j in range(k):
        if sorted(abs(M[i][j]) for i in range(k)) != [0] * (k - 1) + [1]:
            return False
    return True


def signed_perm_matrix(perm, signs):
    """Matrix M with M e_j = signs[j] e_{perm[j]}."""
    k = len(perm)
    M = [[0] * k for _ in range(k)]
    for j in range(k):
        M[perm[j]][j] = signs[j]
    return tuple(map(tuple, M))


W4_PS = [(perm, signs) for perm in itertools.permutations(range(4))
         for signs in itertools.product((1, -1), repeat=4)]
W4 = [signed_perm_matrix(p, s) for p, s in W4_PS]
I4 = identity(4)
MINUS_I4 = scalar(-1, 4)


# ---------------------------------------------------------------- quaternions

def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


QE = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]


def Lmat(al):
    cols = [qmul(al, e) for e in QE]
    return tuple(tuple(cols[j][i] for j in range(4)) for i in range(4))


def Rmat(al):
    cols = [qmul(e, al) for e in QE]
    return tuple(tuple(cols[j][i] for j in range(4)) for i in range(4))


# ---------------------------------------------------------------- finite groups

def gorder(g, mul, e):
    k, x = 1, g
    while x != e:
        x = mul(x, g)
        k += 1
        if k > 10000:
            raise RuntimeError("element order too large")
    return k


def generate(gens, mul, e):
    S = {e}
    frontier = [e]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in S:
                    S.add(y)
                    nxt.append(y)
        frontier = nxt
    return S


def is_group(G, mul, e):
    S = set(G)
    if e not in S:
        return False
    if any(mul(a, b) not in S for a in G for b in G):
        return False
    return all(any(mul(a, b) == e for b in G) for a in G)


def group_type(G, mul, e):
    """Isomorphism type for orders 1, 2, 4, 8 (complete); invariants otherwise."""
    G = list(G)
    n = len(G)
    orders = Counter(gorder(g, mul, e) for g in G)
    abelian = all(mul(a, b) == mul(b, a) for a in G for b in G)
    inv2 = orders.get(2, 0)
    if n == 1:
        return "1"
    if n == 2:
        return "C2"
    if n == 4:
        return "C4" if orders.get(4, 0) else "C2^2"
    if n == 8:
        if orders.get(8, 0):
            return "C8"
        if abelian:
            return {3: "C4xC2", 7: "C2^3"}.get(inv2, "?")
        return {5: "D4", 1: "Q8"}.get(inv2, "?")
    center = [z for z in G if all(mul(z, g) == mul(g, z) for g in G)]
    return (f"order{n}(abelian={abelian}, |Z|={len(center)}, "
            f"orders={dict(sorted(orders.items()))})")


def is_Q8_by_presentation(G, mul, e):
    """True iff G has order 8 and elements a, b with a^4 = 1 != a^2 = b^2 and
    b a b^-1 = a^-1 generating G.  Such a group is a quotient of Q8 of order 8."""
    G = list(G)
    if len(G) != 8:
        return False

    def inv(x):
        return next(y for y in G if mul(x, y) == e)

    for a in G:
        a2 = mul(a, a)
        if a2 == e or mul(a2, a2) != e:
            continue
        for b in G:
            if mul(b, b) != a2:
                continue
            if mul(mul(b, a), inv(b)) != inv(a):
                continue
            if len(generate([a, b], mul, e)) == 8:
                return True
    return False


def quotient_by_central(G, z, mul, e):
    """Quotient of G by the central subgroup <z> of order 2, as (reps, mul', e')."""
    def rep(x):
        return min(x, mul(z, x))

    reps = sorted({rep(g) for g in G})
    return reps, (lambda x, y: rep(mul(x, y))), rep(e)


def pair_mul(x, y):
    return (matmul(x[0], y[0]), matmul(x[1], y[1]))


PAIR_E = (I4, I4)
PAIR_Z = (MINUS_I4, MINUS_I4)


# ---------------------------------------------------------------- classification

def row_normal_form(rows):
    out = []
    for r in rows:
        out.append(tuple(r) if r[0] > 0 else tuple(-x for x in r))
    out.sort()
    return tuple(out)


def canon(Q):
    """Complete invariant of Q under Q -> A Q B (A, B signed permutations),
    valid when every entry of the first column of every A Q B is nonzero
    (true for odd entries)."""
    best = None
    for perm, signs in W4_PS:
        rows = [[signs[j] * r[perm[j]] for j in range(4)] for r in Q]
        t = row_normal_form(rows)
        if best is None or t < best:
            best = t
    return best


def stabilizer(Q, n):
    """All (A, B) in W(B4)^2 with A Q = Q B, using Q^-1 = Q^T / n."""
    Qt = transpose(Q)
    out = []
    for A in W4:
        X = matmul(Qt, matmul(A, Q))
        if all(x % n == 0 for row in X for x in row):
            B = tuple(tuple(x // n for x in row) for row in X)
            if is_signed_perm(B):
                if matmul(A, Q) != matmul(Q, B):
                    raise AssertionError("stabilizer pair fails A Q = Q B")
                out.append((A, B))
    return out


def classify(n, want_classes=True):
    """Enumerate all 4x4 integer Q with odd entries and Q Q^T = n I.

    Returns (total_count, classes) where total_count counts every such Q
    (ordered rows, all signs) and classes maps canon -> representative.
    Every Q is equivalent under column signed permutations to one whose first
    row is a sorted positive representative r; we enumerate those and count
    the rest through the orbit of r."""
    V = odd_vectors(n)
    reps = sorted({tuple(sorted((abs(x) for x in v), reverse=True)) for v in V})
    orbit_size = Counter(tuple(sorted((abs(x) for x in v), reverse=True)) for v in V)
    total = 0
    classes = {}
    for r in reps:
        V1 = [v for v in V if v[0] > 0 and dot(v, r) == 0]
        nb = [set() for _ in V1]
        for i in range(len(V1)):
            for j in range(i + 1, len(V1)):
                if dot(V1[i], V1[j]) == 0:
                    nb[i].add(j)
        T = 0
        for i in range(len(V1)):
            for j in nb[i]:
                for l in nb[i] & nb[j]:
                    T += 1
                    if want_classes:
                        Q = (r, V1[i], V1[j], V1[l])
                        c = canon(Q)
                        if c not in classes:
                            classes[c] = Q
        total += orbit_size[r] * 48 * T
    return total, classes, V, reps


# ---------------------------------------------------------------- n x n matrices

def is_hadamard(H):
    n = len(H)
    for i in range(n):
        if any(x not in (1, -1) for x in H[i]):
            return False
        for j in range(i, n):
            if dot(H[i], H[j]) != (n if i == j else 0):
                return False
    return True


def column_part(H, Atgt, Asgn, lookup=None):
    """Given a signed row permutation A (A e_i = Asgn[i] e_{Atgt[i]}), return
    (Btgt, Bsgn) with A H = H B if such a signed permutation B exists."""
    n = len(H)
    if lookup is None:
        lookup = column_lookup(H)
    Bt, Bs = [], []
    for j in range(n):
        v = [0] * n
        for i in range(n):
            v[Atgt[i]] = Asgn[i] * H[i][j]
        hit = lookup.get(tuple(v))
        if hit is None:
            return None
        Bt.append(hit[0])
        Bs.append(hit[1])
    return Bt, Bs


def column_lookup(H):
    n = len(H)
    lk = {}
    for j in range(n):
        c = tuple(H[i][j] for i in range(n))
        lk[c] = (j, 1)
        lk[tuple(-x for x in c)] = (j, -1)
    return lk


def cycle_type(tgt):
    n = len(tgt)
    seen = [False] * n
    ct = Counter()
    for i in range(n):
        if not seen[i]:
            L, x = 0, i
            while not seen[x]:
                seen[x] = True
                x = tgt[x]
                L += 1
            ct[L] += 1
    return dict(ct)


def orbit_quotient(H, row_orbits, col_orbits):
    """B[a][b] = sum over column orbit b of H[i][.] for i in row orbit a;
    returns None if not constant on the row orbit."""
    B = []
    for ro in row_orbits:
        row = []
        for co in col_orbits:
            sums = {sum(H[i][j] for j in co) for i in ro}
            if len(sums) != 1:
                return None
            row.append(sums.pop())
        B.append(tuple(row))
    return tuple(B)


def paley1(q):
    chi = [-1] * q
    chi[0] = 0
    for x in range(1, q):
        chi[x * x % q] = 1
    n = q + 1
    H = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == 0 and j == 0:
                s = 0
            elif i == 0:
                s = 1
            elif j == 0:
                s = -1
            else:
                s = chi[(j - i) % q]
            H[i][j] = s + (1 if i == j else 0)
    return H


def williamson_rows(p):
    """Four symmetric +-1 circulant first rows A, B, C, D of order p with
    A^2 + B^2 + C^2 + D^2 = 4p I (meet in the middle on periodic autocorrelation)."""
    half = (p - 1) // 2
    rows = []
    for xs in itertools.product((1, -1), repeat=half + 1):
        rows.append(tuple(xs[min(t, p - t)] for t in range(p)))

    def paf(r):
        return tuple(sum(r[t] * r[(t + s) % p] for t in range(p)) for s in range(1, half + 1))

    pafs = [paf(r) for r in rows]
    pairs = {}
    for i in range(len(rows)):
        for j in range(i, len(rows)):
            pairs.setdefault(tuple(x + y for x, y in zip(pafs[i], pafs[j])), (i, j))
    for key, (i, j) in sorted(pairs.items()):
        neg = tuple(-x for x in key)
        if neg in pairs:
            k, l = pairs[neg]
            return rows[i], rows[j], rows[k], rows[l]
    return None


WILLIAMSON_PATTERN = [[(0, 1), (1, 1), (2, 1), (3, 1)],
                      [(1, -1), (0, 1), (3, -1), (2, 1)],
                      [(2, -1), (3, 1), (0, 1), (1, -1)],
                      [(3, -1), (2, -1), (1, 1), (0, 1)]]


def williamson_hadamard(p):
    rows = williamson_rows(p)
    if rows is None:
        return None, None
    n = 4 * p
    H = [[0] * n for _ in range(n)]
    for a in range(4):
        for b in range(4):
            which, s = WILLIAMSON_PATTERN[a][b]
            r = rows[which]
            for t in range(p):
                for u in range(p):
                    H[a * p + t][b * p + u] = s * r[(u - t) % p]
    return H, rows


def shift_perm(p, k, m=1, offsets=None, orbit_perm=None):
    """Targets of e_(a,t) -> e_(rho(a), m t + u_a), coordinates (a,t) = a p + t."""
    offsets = offsets or [0] * k
    orbit_perm = orbit_perm or list(range(k))
    return [orbit_perm[i // p] * p + (m * (i % p) + offsets[i // p]) % p
            for i in range(p * k)]


def block_shift(p, k):
    """The generator pi: (a, t) -> (a, t + 1) on k orbits of length p."""
    tgt = shift_perm(p, k, offsets=[1] * k)
    if cycle_type(tgt) != {p: k}:
        raise AssertionError("block_shift is not k disjoint p-cycles")
    return tgt


def normal_form_of(tgt, sgn, p, k, m):
    """If the signed permutation e_(b,s) -> sgn e_tgt has the form
    e_(b,s) -> delta_b e_(rho(b), m s + v_b), return (rho, delta, v); else None."""
    rho, delta, v = [], [], []
    for b in range(k):
        t0 = tgt[b * p]
        rb, vb = t0 // p, t0 % p
        db = sgn[b * p]
        for s in range(p):
            if tgt[b * p + s] != rb * p + (m * s + vb) % p or sgn[b * p + s] != db:
                return None
        rho.append(rb)
        delta.append(db)
        v.append(vb)
    return rho, delta, v


def orbit_matrix(rho, signs):
    k = len(rho)
    M = [[0] * k for _ in range(k)]
    for a in range(k):
        M[rho[a]][a] = signs[a]
    return tuple(map(tuple, M))


def search_normalizer(H, p, k, orbit_actions, multipliers):
    """Scan every signed row permutation of the form
    e_(a,t) -> eps_a e_(rho(a), m t + u_a) for the given (rho, eps) and m, and
    keep those that are the row part of an automorphism.  The column part is
    recovered by matching columns, without assuming its form."""
    n = p * k
    lookup = column_lookup(H)
    cols = [[H[i][j] for i in range(n)] for j in range(n)]
    smap = {(m, u): [(m * t + u) % p for t in range(p)]
            for m in multipliers for u in range(p)}
    found = []
    for rho, eps in orbit_actions:
        sgn = [eps[i // p] for i in range(n)]
        for m in multipliers:
            for u in itertools.product(range(p), repeat=k):
                tgt = [0] * n
                for a in range(k):
                    base, off, sm = rho[a] * p, a * p, smap[(m, u[a])]
                    for t in range(p):
                        tgt[off + t] = base + sm[t]
                Bt, Bs, ok = [], [], True
                for j in range(n):
                    c = cols[j]
                    v = [0] * n
                    for i in range(n):
                        v[tgt[i]] = sgn[i] * c[i]
                    hit = lookup.get(tuple(v))
                    if hit is None:
                        ok = False
                        break
                    Bt.append(hit[0])
                    Bs.append(hit[1])
                if ok:
                    found.append({"rho": tuple(rho), "eps": tuple(eps), "m": m,
                                  "u": u, "Btgt": Bt, "Bsgn": Bs})
    return found


# ---------------------------------------------------------------- sections

def section_arith():
    print("\n== arith: primitives and controls")
    check("599 is prime", is_prime(PR))
    check("2396 = 4 * 599", N == 4 * PR)
    check("598 = 2 * 13 * 23", factorize(PR - 1) == {2: 1, 13: 1, 23: 1}, str(factorize(PR - 1)))
    check("|W(B4)| = 2^4 * 4! = 384 = 2^7 * 3", len(W4) == 384 and factorize(384) == {2: 7, 3: 1})
    W4set = set(W4)
    check("W(B4) is closed under matrix product (all 384^2 products)",
          len(W4set) == 384 and all(matmul(a, b) in W4set for a in W4 for b in W4))
    check("gcd(|W(B4)|, 13 * 23) = 1", math.gcd(384, 13 * 23) == 1)
    check("NEG gcd(|W(B4)|, 3) != 1 (an ell = 3 analogue would not be blocked)", math.gcd(384, 3) != 1)
    check("v_599(2396!) = 4 (Sylow order is not forced to be 599 by counting alone)",
          v_p_factorial(N, PR) == 4)
    # Jacobi, odd form
    bad = []
    for n in range(1, 301):
        cnt = len(odd_vectors(n))
        expect = 16 * divisor_sum(n // 4) if n % 8 == 4 else 0
        if cnt != expect:
            bad.append((n, cnt, expect))
    check("odd four-squares count = 16 sigma(n/4) for n = 4 mod 8, else 0 (n <= 300)",
          not bad, f"mismatches={bad[:3]}")
    check("NEG n = 2392 (0 mod 8) has no odd four-square representation", len(odd_vectors(2392)) == 0)
    v = odd_vectors(N)
    check("odd four-square representations of 2396 = 16 * sigma(599) = 9600",
          len(v) == 9600 == 16 * divisor_sum(PR), f"{len(v)}")
    # quaternion controls
    i, j, k = QE[1], QE[2], QE[3]
    check("quaternion units: ij = k, jk = i, ki = j, i^2 = -1",
          qmul(i, j) == k and qmul(j, k) == i and qmul(k, i) == j and qmul(i, i) == (-1, 0, 0, 0))
    al, be = (3, -1, 5, 7), (1, 9, -3, 3)
    check("L(ab) = L(a)L(b), R(ab) = R(b)R(a), L and R commute",
          Lmat(qmul(al, be)) == matmul(Lmat(al), Lmat(be)) and
          Rmat(qmul(al, be)) == matmul(Rmat(be), Rmat(al)) and
          matmul(Lmat(al), Rmat(be)) == matmul(Rmat(be), Lmat(al)))
    check("L(a) L(a)^T = N(a) I", matmul(Lmat(al), transpose(Lmat(al))) == scalar(dot(al, al), 4))
    # group-type identifier controls
    Q8u = [tuple(s * x for x in e) for e in QE for s in (1, -1)]
    G = [Lmat(u) for u in Q8u]
    check("identifier: left unit quaternions -> Q8", group_type(G, matmul, I4) == "Q8"
          and is_Q8_by_presentation(G, matmul, I4))
    r = ((0, -1, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    s = ((1, 0, 0, 0), (0, -1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    D4 = generate([r, s], matmul, I4)
    check("NEG identifier: square symmetries -> D4, not Q8",
          group_type(D4, matmul, I4) == "D4" and not is_Q8_by_presentation(D4, matmul, I4))
    c8 = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0))
    C8 = generate([c8], matmul, I4)
    check("identifier: signed 4-cycle with one minus -> C8", group_type(C8, matmul, I4) == "C8")
    d = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, -1, 0), (0, 0, 0, 1))
    C42 = generate([r, d], matmul, I4)
    check("identifier: <r> x <diag> -> C4xC2", group_type(C42, matmul, I4) == "C4xC2")
    flips = [tuple(tuple(-1 if ii == jj == t else (1 if ii == jj else 0) for jj in range(4))
                   for ii in range(4)) for t in range(3)]
    E8 = generate(flips, matmul, I4)
    check("identifier: three coordinate sign flips -> C2^3", group_type(E8, matmul, I4) == "C2^3")


def section_i():
    print("\n== (i): fixed points, Sylow, orbit quotient")
    # Fixed-point lemma arithmetic: an element of order p with k cycles of length p
    # and f = n - p k fixed points forces f p k <= n k, i.e. f <= n / p.
    allowed = [kk for kk in range(1, 5) if (N - PR * kk) * PR * kk <= N * kk]
    check("n = 2396, p = 599: only k = 4 cycles (f = 0) survives f*p*k <= n*k", allowed == [4], str(allowed))
    allowed3 = [kk for kk in range(1, 5) if (12 - 3 * kk) * 3 * kk <= 12 * kk]
    check("NEG n = 12, p = 3: bound does not force f = 0 (k = 3, f = 3 survives)", 3 in allowed3, str(allowed3))
    allowed5 = [kk for kk in range(1, 5) if (20 - 5 * kk) * 5 * kk <= 20 * kk]
    check("n = 20, p = 5: only k = 4 survives (p >= 5 is the operative hypothesis)", allowed5 == [4])
    # Sylow arithmetic: a group of order 599^2 in S_2396 has orbits of size 1 or 599 only,
    # so a point stabilizer of order 599 exists, contradicting f = 0.
    check("599^2 > 2396, so orbits of a 599-group on 2396 points have size 1 or 599",
          PR * PR > N)
    # Positive controls on real Hadamard matrices.
    for q in (11, 19, 23):
        H = paley1(q)
        n = q + 1
        ok_h = is_hadamard(H)
        sig = [0] + [1 + (i % q) for i in range(1, n)]          # x -> x + 1 on GF(q), fixes infinity
        cp = column_part(H, sig, [1] * n)
        ct_r = cycle_type(sig)
        ct_c = cycle_type(cp[0]) if cp else None
        f = ct_r.get(1, 0)
        Bq = orbit_quotient(H, [[0], list(range(1, n))], [[0], list(range(1, n))])
        lam = (1, q)
        lhs = tuple(tuple(sum(Bq[a][b1] * lam[a] * Bq[a][b2] for a in range(2)) for b2 in range(2))
                    for b1 in range(2)) if Bq else None
        rhs = ((n * lam[0], 0), (0, n * lam[1]))
        check(f"Paley I order {n}: Hadamard, shift is an automorphism, row and column cycle types "
              f"agree, f = {f} <= n/p, B^T L B = n L",
              ok_h and cp is not None and ct_r == ct_c and f * q <= n and lhs == rhs,
              f"rows {ct_r}, cols {ct_c}, B = {Bq}")
    for p in (5, 7, 11):
        H, rows = williamson_hadamard(p)
        n = 4 * p
        sig = block_shift(p, 4)
        cp = column_part(H, sig, [1] * n)
        orbits = [list(range(a * p, a * p + p)) for a in range(4)]
        Q = orbit_quotient(H, orbits, orbits)
        okQ = Q is not None and matmul(Q, transpose(Q)) == scalar(n, 4) and all(x % 2 for r in Q for x in r)
        check(f"Williamson order {n}: Hadamard, block shift is an automorphism with 4 free cycles "
              f"each side, Q Q^T = {n} I with odd entries",
              is_hadamard(H) and cp is not None and cycle_type(sig) == {p: 4}
              and cycle_type(cp[0]) == {p: 4} and okQ, f"Q = {Q}")
    # Negative: a perturbed Q fails.
    Qbad = ((49, 1, 1, 1),) + tuple((1, 1, 1, 1) for _ in range(3))
    check("NEG orbit-sum test rejects a non-orthogonal odd 4x4 matrix",
          matmul(Qbad, transpose(Qbad)) != scalar(N, 4))


def section_ii(quick):
    print("\n== (ii): normalizer action, affine form, kernel")
    # Brute-force lemma: permutations normalizing <pi> (pi = k disjoint p-cycles)
    # are exactly the affine maps (a,t) -> (rho a, m t + u_a); count (p-1) p^k k!.
    for p, k in ((3, 2), (5, 1), (7, 1), (3, 3)):
        n = p * k
        pi = block_shift(p, k)
        pows = {}
        x = list(range(n))
        for m in range(1, p):
            x = [pi[y] for y in x]
            pows[tuple(x)] = m
        cnt, affine_ok = 0, True
        for sigma in itertools.permutations(range(n)):
            inv = [0] * n
            for a, b in enumerate(sigma):
                inv[b] = a
            conj = tuple(sigma[pi[inv[y]]] for y in range(n))
            m = pows.get(conj)
            if m is None:
                continue
            cnt += 1
            if normal_form_of(list(sigma), [1] * n, p, k, m) is None:
                affine_ok = False
        expect = (p - 1) * p ** k * math.factorial(k)
        check(f"brute force S_{n}, p={p}, k={k}: normalizer of <pi> has {expect} elements, all affine "
              f"with multiplier = conjugation exponent", cnt == expect and affine_ok, f"{cnt}")
    # Signed version on 6 points: signs must be constant on orbits.
    p, k = 3, 2
    n = p * k
    pi = block_shift(p, k)
    pi_pows = {}
    x = list(range(n))
    for m in range(1, p):
        x = [pi[y] for y in x]
        pi_pows[tuple(x)] = m
    cnt, ok = 0, True
    for sigma in itertools.permutations(range(n)):
        inv = [0] * n
        for a, b in enumerate(sigma):
            inv[b] = a
        for sg in itertools.product((1, -1), repeat=n):
            # g = (sigma, sg): e_i -> sg[i] e_sigma(i).  g pi g^-1 e_y:
            # g^-1 e_y = sg[inv y] e_inv(y); pi -> e_pi(inv y); g -> sg[pi inv y] e_sigma(pi inv y)
            tg = tuple(sigma[pi[inv[y]]] for y in range(n))
            sgn_ok = all(sg[inv[y]] * sg[pi[inv[y]]] == 1 for y in range(n))
            m = pi_pows.get(tg)
            if m is None or not sgn_ok:
                continue
            cnt += 1
            if normal_form_of(list(sigma), [sg[i] for i in range(n)], p, k, m) is None:
                ok = False
    check("brute force signed perms on 6 points: normalizer of <pi> has (p-1) p^k k! 2^k = 144 "
          "elements, each with sign constant on orbits", cnt == 144 and ok, f"{cnt}")

    # Full N(P) of a Williamson Hadamard matrix of order 20.
    p, k = 5, 4
    H, rows = williamson_hadamard(p)
    n = p * k
    orbits = [list(range(a * p, a * p + p)) for a in range(k)]
    Q = orbit_quotient(H, orbits, orbits)
    if quick:
        actions = [((0, 1, 2, 3), (1, 1, 1, 1))]
        print("  (quick: order-20 scan restricted to trivial orbit action)")
    else:
        actions = [(rho, eps) for rho in itertools.permutations(range(k))
                   for eps in itertools.product((1, -1), repeat=k)]
    mults = list(range(1, p))
    t0 = time.time()
    found = search_normalizer(H, p, k, actions, mults)
    print(f"  order-20 scan: {len(actions) * len(mults) * p ** k} candidates, "
          f"{len(found)} automorphisms, {time.time() - t0:.1f}s")
    images, compat, colform = set(), True, True
    kernel = []
    for g in found:
        nf = normal_form_of(g["Btgt"], g["Bsgn"], p, k, g["m"])
        if nf is None:
            colform = False
            continue
        Abar = orbit_matrix(g["rho"], g["eps"])
        Bbar = orbit_matrix(nf[0], nf[1])
        if matmul(Abar, Q) != matmul(Q, Bbar):
            compat = False
        images.add((Abar, Bbar, g["m"]))
        if Abar == I4 and g["m"] == 1:
            kernel.append((g["u"], tuple(nf[2])))
    check("order 20: every column part has the normalizer form with the same multiplier and "
          "orbit-constant signs", colform and len(found) > 0)
    check("order 20: orbit actions satisfy Abar Q = Q Bbar", compat)
    check("order 20: kernel of (orbit action, multiplier) is exactly P",
          len(kernel) == p and all(len(set(u)) == 1 and u == v for u, v in kernel),
          f"{len(kernel)} elements")
    stabA = {A for A, B in stabilizer(Q, n)}
    if not quick:
        check("order 20: |N(P)| = p * |image| (the map N(P)/P -> Stab(Q) x Aut(P) is injective)",
              len(found) == p * len(images), f"|N(P)| = {len(found)}, |image| = {len(images)}")
        img = list(images)
        mul3 = lambda x, y: (matmul(x[0], y[0]), matmul(x[1], y[1]), x[2] * y[2] % p)
        check("order 20: image is a subgroup of Stab(Q) x Aut(P)",
              is_group(img, mul3, (I4, I4, 1)) and all(a in stabA for a, b, m in img),
              f"N(P)/P type {group_type(img, mul3, (I4, I4, 1))}, |Stab(Q)| = {len(stabA)}, "
              f"multipliers {sorted({m for _, _, m in img})}")


def affine_cycle_ok(m, w, p, ell):
    seen = bytearray(p)
    ct = Counter()
    for x0 in range(p):
        if seen[x0]:
            continue
        L, x = 0, x0
        while not seen[x]:
            seen[x] = 1
            x = (m * x + w) % p
            L += 1
        ct[L] += 1
    return ct == Counter({1: 1, ell: (p - 1) // ell})


def possible_block_sums(ell, p=PR, n=N):
    K = (p - 1) // ell
    vals = {e + ell * j for e in (1, -1) for j in range(-K, K + 1, 2)}
    return sorted(v for v in vals if v * v <= n)


def four_square_rows(vals, n=N):
    vals = sorted(set(abs(v) for v in vals))
    return [c for c in itertools.combinations_with_replacement(vals, 4) if sum(x * x for x in c) == n]


def section_iii():
    print("\n== (iii): ell = 13, 23")
    for ell in (13, 23):
        ms = [m for m in range(2, PR) if mult_order(m, PR) == ell]
        ok = len(ms) == ell - 1 and all(affine_cycle_ok(m, w, PR, ell) for m in ms for w in range(PR))
        check(f"every x -> m x + w mod 599 with ord(m) = {ell}, all w: one fixed point and "
              f"{(PR - 1) // ell} cycles of length {ell}", ok, f"{len(ms)} multipliers x 599 offsets")
    check("NEG m = 1, w = 1: one 599-cycle, no fixed point", not affine_cycle_ok(1, 1, PR, 1)
          and cycle_type([(x + 1) % PR for x in range(PR)]) == {PR: 1})
    check("m = -1: one fixed point and 299 transpositions", affine_cycle_ok(PR - 1, 17, PR, 2))
    for ell in (13, 23):
        vals = possible_block_sums(ell)
        sols = four_square_rows(vals)
        check(f"ell = {ell}: block sums lie in {vals}; no four of them have squares summing to 2396",
              not sols, f"solutions {sols}")
    vals2 = possible_block_sums(2)
    sols2 = four_square_rows(vals2)
    check("NEG ell = 2 (multiplier -1): the same test finds rows, so it is not vacuous",
          len(sols2) > 0, f"{len(sols2)} rows, e.g. {sols2[:2]}")
    reps = sorted({tuple(sorted((abs(x) for x in v), reverse=True)) for v in odd_vectors(N)})
    check("cross-check: every positive odd representation of 2396 has an entry != +-1 mod 26 "
          "and an entry != +-1 mod 46",
          all(any(x % 26 not in (1, 25) for x in r) and any(x % 46 not in (1, 45) for x in r) for r in reps),
          f"{len(reps)} representations")
    # Analogue on a real Hadamard matrix: Williamson order 44, p = 11, ell = 5 (coprime to 384).
    p, k = 11, 4
    H, rows = williamson_hadamard(p)
    t0 = time.time()
    found = search_normalizer(H, p, k, [((0, 1, 2, 3), (1, 1, 1, 1))], list(range(1, p)))
    by_m = Counter(g["m"] for g in found)
    ord_m = {m: mult_order(m, p) for m in range(1, p)}
    n5 = sum(c for m, c in by_m.items() if ord_m[m] in (5, 10))
    print(f"  order-44 scan: {10 * p ** 4} candidates with trivial orbit action, {time.time() - t0:.1f}s, "
          f"found by multiplier {dict(sorted(by_m.items()))}")
    check("order 44 analogue: no automorphism with trivial orbit action and multiplier of order 5 or 10",
          n5 == 0)
    check("order 44: kernel (m = 1) is exactly P (11 elements)", by_m.get(1, 0) == p)
    check("NEG order 44: multiplier -1 does occur (symmetric blocks), so the scan can find elements",
          by_m.get(p - 1, 0) > 0, f"{by_m.get(p - 1, 0)}")
    vals5 = possible_block_sums(5, p=11, n=44)
    check("order 44 analogue: ell = 5 block sums cannot form a row of norm 44",
          not four_square_rows(vals5, 44), f"allowed {vals5}")


def section_iv(show_table):
    print("\n== (iv): classification of odd Q with Q Q^T = n I")
    # Controls on small n.
    t4, c4, _, _ = classify(4)
    st4 = stabilizer(next(iter(c4.values())), 4) if c4 else []
    check("n = 4: 768 Hadamard matrices of order 4, one class, stabilizer order 192",
          t4 == 768 and len(c4) == 1 and len(st4) == 192, f"{t4}, {len(c4)}, {len(st4)}")
    for n in (12, 20, 28, 36, 44, 52, 60):
        tot, cl, _, _ = classify(n)
        stabs = [stabilizer(Q, n) for Q in cl.values()]
        orbsum = sum(147456 // len(s) for s in stabs)
        check(f"n = {n}: orbit-stabilizer sum equals the direct count",
              orbsum == tot, f"{len(cl)} classes, stabilizer orders {sorted(Counter(len(s) for s in stabs).items())}")
    # Main case.
    t0 = time.time()
    total, classes, V, reps = classify(N)
    print(f"  n = 2396: {len(reps)} positive sorted representations, {len(classes)} classes, "
          f"{total} matrices, {time.time() - t0:.1f}s")
    stabs = {c: stabilizer(Q, N) for c, Q in classes.items()}
    check("n = 2396: 50 classes", len(classes) == 50, f"{len(classes)}")
    check("n = 2396: every stabilizer has order 8", all(len(s) == 8 for s in stabs.values()),
          str(sorted(Counter(len(s) for s in stabs.values()).items())))
    check("n = 2396: direct count 921600 = sum over classes of 147456/|Stab|",
          total == sum(147456 // len(s) for s in stabs.values()) == 921600, f"{total}")
    types = Counter(group_type(s, pair_mul, PAIR_E) for s in stabs.values())
    check("n = 2396: every stabilizer is a group of type Q8 (invariants)", types == Counter({"Q8": 50}), str(types))
    check("n = 2396: every stabilizer is Q8 (explicit presentation)",
          all(is_Q8_by_presentation(s, pair_mul, PAIR_E) for s in stabs.values()))
    check("n = 2396: every stabilizer contains the global sign (-I, -I)", all(PAIR_Z in s for s in stabs.values()))
    qtypes = Counter()
    for s in stabs.values():
        reps_q, mq, eq = quotient_by_central(s, PAIR_Z, pair_mul, PAIR_E)
        qtypes[group_type(reps_q, mq, eq)] += 1
    check("n = 2396: each stabilizer modulo the global sign is C2^2", qtypes == Counter({"C2^2": 50}), str(qtypes))
    # Quaternion structure: every class contains some L(alpha); classes come in transpose pairs.
    Lclass = {}
    for r in reps:
        for perm in itertools.permutations(r):
            for sg in ((1, 1, 1, 1), (1, 1, 1, -1)):
                al = tuple(s * x for s, x in zip(sg, perm))
                Lclass.setdefault(canon(Lmat(al)), []).append(al)
    check("n = 2396: every class contains a left-multiplication matrix L(alpha)",
          set(Lclass) == set(classes), f"{len(set(Lclass) & set(classes))} of {len(classes)}")
    rep_of_class = {c: {tuple(sorted((abs(x) for x in a), reverse=True)) for a in als}
                    for c, als in Lclass.items()}
    per_rep = Counter(next(iter(s)) for s in rep_of_class.values() if len(s) == 1)
    distinct = [r for r in reps if len(set(r)) == 4]
    repeated = [r for r in reps if len(set(r)) < 4]
    check(f"n = 2396: each class meets L(alpha) for one positive representation only; the "
          f"{len(distinct)} representations with distinct entries meet 2 classes each, the "
          f"{len(repeated)} with a repeated entry meet 1 class each",
          all(len(s) == 1 for s in rep_of_class.values()) and len(per_rep) == len(reps)
          and all(per_rep[r] == 2 for r in distinct) and all(per_rep[r] == 1 for r in repeated)
          and 2 * len(distinct) + len(repeated) == len(classes),
          f"repeated: {repeated}")
    Rhit = {canon(Rmat(al)) for als in Lclass.values() for al in als}
    check("n = 2396: right-multiplication matrices R(alpha) meet the same 50 classes",
          Rhit == set(classes))
    tpairs = {c: canon(transpose(Q)) for c, Q in classes.items()}
    rep1 = {c: next(iter(s)) for c, s in rep_of_class.items()}
    check("n = 2396: transpose is an involution on classes; it swaps the two classes of a "
          "distinct-entry representation and fixes the class of a repeated-entry one",
          all(tpairs[tpairs[c]] == c for c in classes)
          and all((tpairs[c] == c) == (len(set(rep1[c])) < 4) for c in classes),
          f"{sum(1 for c in classes if tpairs[c] == c)} self-transpose classes")
    units = [tuple(s * x for x in e) for e in QE for s in (1, -1)]
    explicit = True
    for c, als in Lclass.items():
        La = Lmat(als[0])
        st = set(stabilizer(La, N))
        if st != {(Rmat(u), Rmat(u)) for u in units}:
            explicit = False
    check("n = 2396: for an L(alpha) in each class, Stab(L(alpha)) = {(R(u), R(u)) : u in "
          "{+-1, +-i, +-j, +-k}} exactly", explicit)
    # Negative controls.
    evs =[v for v in itertools.product(range(25), repeat=4) if sum(x * x for x in v) == PR]
    a0 = tuple(2 * x for x in evs[0])
    Le = Lmat(a0)
    check("NEG L(2 beta) with N(beta) = 599 has Q Q^T = 2396 I but even entries, so it is excluded",
          matmul(Le, transpose(Le)) == scalar(N, 4) and all(x % 2 == 0 for r in Le for x in r),
          f"beta = {evs[0]}, |Stab| = {len(stabilizer(Le, N))}")
    Q0 = next(iter(classes.values()))
    A_bad = signed_perm_matrix((1, 0, 2, 3), (1, 1, 1, 1))
    check("NEG a transposition with identity column part is not in a stabilizer",
          matmul(A_bad, Q0) != Q0)
    if show_table:
        print("\n  class table: representation (a,b,c,d) | class rep | |Stab| | type | transpose partner")
        names = {c: i for i, c in enumerate(sorted(classes))}
        for c in sorted(classes):
            al = Lclass[c][0]
            print(f"  C{names[c]:02d}  L{al}  rows={classes[c]}  |Stab|={len(stabs[c])}  "
                  f"{group_type(stabs[c], pair_mul, PAIR_E)}  T-> C{names[tpairs[c]]:02d}")
    return classes, stabs


def section_concl(classes=None, stabs=None):
    print("\n== conclusion: Q8 x C2")
    if stabs is None:
        _, classes, _, _ = classify(N)
        stabs = {c: stabilizer(Q, N) for c, Q in classes.items()}
    S = next(iter(stabs.values()))
    G = [(s, m) for s in S for m in (1, PR - 1)]
    mul = lambda x, y: (pair_mul(x[0], y[0]), x[1] * y[1] % PR)
    e = (PAIR_E, 1)
    z = (PAIR_Z, 1)
    check("Stab(Q) x {+-1 in Aut(P)} is a group of order 16", is_group(G, mul, e) and len(G) == 16,
          group_type(G, mul, e))
    reps_q, mq, eq = quotient_by_central(G, z, mul, e)
    check("(Q8 x C2) / <global sign> has order 8 and type C2^3",
          len(reps_q) == 8 and group_type(reps_q, mq, eq) == "C2^3")
    subs = set()
    for trip in itertools.combinations_with_replacement(range(16), 3):
        subs.add(frozenset(generate([G[t] for t in trip] + [z], mul, e)))
    kinds = Counter()
    for H in subs:
        kinds[(len(H), group_type(H, mul, e) if len(H) <= 8 else "Q8xC2")] += 1
    print(f"  subgroups of Q8 x C2 containing the global sign: {len(subs)}; "
          f"(order, type) -> count: {dict(sorted(kinds.items()))}")
    check("possible N(P)/P types: C2, C4, C2^2, C4xC2, Q8, Q8xC2",
          {t for _, t in kinds} == {"C2", "C4", "C2^2", "C4xC2", "Q8", "Q8xC2"})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--table", action="store_true")
    ap.add_argument("--only", choices=["arith", "i", "ii", "iii", "iv", "concl"])
    args = ap.parse_args()
    t0 = time.time()
    sel = args.only
    classes = stabs = None
    if sel in (None, "arith"):
        section_arith()
    if sel in (None, "i"):
        section_i()
    if sel in (None, "ii"):
        section_ii(args.quick)
    if sel in (None, "iii"):
        section_iii()
    if sel in (None, "iv"):
        classes, stabs = section_iv(args.table)
    if sel in (None, "concl"):
        section_concl(classes, stabs)
    nfail = sum(1 for _, ok in RESULTS if not ok)
    print(f"\n{len(RESULTS) - nfail} passed, {nfail} failed, {time.time() - t0:.1f}s")
    sys.exit(1 if nfail else 0)


if __name__ == "__main__":
    main()
