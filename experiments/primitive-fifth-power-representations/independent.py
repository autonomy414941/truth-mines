#!/usr/bin/env python3
"""Primitive order-5 pairs in SL(3) over the fifth cyclotomic integers.

Exact arithmetic in R = Z[z]/(1 + z + z^2 + z^3 + z^4).  An element of R is
the coefficient tuple (c0, c1, c2, c3) of c0 + c1 z + c2 z^2 + c3 z^3;
products are folded modulo z^5 - 1 and reduced with z^4 = -1 - z - z^2 - z^3.

  1. traces of determinant-one 3x3 matrices M with M^5 = I;
  2. Nielsen moves on (tr A, tr B, tr AB, tr AB^-1) derived from
     Cayley-Hamilton and compared with the general eight-trace moves;
  3. pruning of the 7^4 profiles to the largest Nielsen-closed set;
  4. comparison with the profiles of simultaneously diagonal pairs;
  5. A = diag(z^k, z^-k, 1), B = [[0,1,0],[-q,0,1],[-q,0,q]] and B^T with
     q = 1 + z^k + z^-k for k = 1, 2, 3, 4;
  6. Nielsen walks on matrices against the predicted traces;
  7. negative controls.
"""

import sys
from functools import lru_cache
from itertools import product

N = 5  # z is a primitive 5th root of unity

FAILED = []
TALLY = {"checks": 0}
COUNTS = []


def check(label, ok, detail=""):
    TALLY["checks"] += 1
    if not ok:
        FAILED.append(label)
    line = "  [%s] %s" % ("ok" if ok else "FAIL", label)
    if detail:
        line += " : " + detail
    print(line)
    return ok


def check_all(label, items):
    bad = [name for name, ok in items if not ok]
    if bad:
        detail = "failed: " + "; ".join(bad)
    else:
        detail = "all %d hold" % len(items)
    return check(label, not bad, detail)


def count(label, value):
    COUNTS.append((label, value))
    print("     %s: %s" % (label, value))


# ---------------------------------------------------------------------------
# The ring Z[z]/(1 + z + z^2 + z^3 + z^4)
# ---------------------------------------------------------------------------

def reduce5(c):
    """Reduce coefficients taken modulo z^5 - 1 to the basis 1, z, z^2, z^3."""
    t = c[4]
    return (c[0] - t, c[1] - t, c[2] - t, c[3] - t)


def r_int(n):
    return (n, 0, 0, 0)


ZERO = r_int(0)
ONE = r_int(1)


def r_zpow(k):
    c = [0] * N
    c[k % N] = 1
    return reduce5(c)


def r_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def r_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def r_neg(x):
    return (-x[0], -x[1], -x[2], -x[3])


def r_mul(x, y):
    c = [0] * N
    for i in range(4):
        a = x[i]
        if a:
            for j in range(4):
                b = y[j]
                if b:
                    c[(i + j) % N] += a * b
    return reduce5(c)


def r_sum(items):
    s = ZERO
    for item in items:
        s = r_add(s, item)
    return s


def r_galois(x, k):
    """Image of x under the ring automorphism z -> z^k (k prime to 5)."""
    c = [0] * N
    for i in range(4):
        c[(i * k) % N] += x[i]
    return reduce5(c)


def r_conj(x):
    """Complex conjugation z -> z^-1."""
    return r_galois(x, N - 1)


def r_str(x):
    """Representative over 1, z, ..., z^4 whose least coefficient is 0."""
    c = list(x) + [0]
    m = min(c)
    terms = []
    for i, v in enumerate(c):
        v -= m
        if v == 0:
            continue
        if i == 0:
            terms.append(str(v))
        else:
            mono = "z" if i == 1 else "z^%d" % i
            terms.append(mono if v == 1 else "%d%s" % (v, mono))
    return " + ".join(terms) if terms else "0"


def r_over_q(x, q):
    """Integers (a, b) with x = a + b q, or None."""
    j = next(i for i in (1, 2, 3) if q[i] != 0)
    if x[j] % q[j]:
        return None
    b = x[j] // q[j]
    a = x[0] - b * q[0]
    if r_add(r_int(a), r_mul(r_int(b), q)) != x:
        return None
    return a, b


def mono_str(e):
    e %= N
    if e == 0:
        return "1"
    return "z" if e == 1 else "z^%d" % e


def spectrum_str(sp):
    return "{" + ", ".join(mono_str(e) for e in sp) + "}"


# ---------------------------------------------------------------------------
# 3x3 matrices over the ring
# ---------------------------------------------------------------------------

def m_diag(a, b, c):
    return ((a, ZERO, ZERO), (ZERO, b, ZERO), (ZERO, ZERO, c))


I3 = m_diag(ONE, ONE, ONE)
O3 = m_diag(ZERO, ZERO, ZERO)


def m_mul(P, Q):
    return tuple(
        tuple(r_sum(r_mul(P[i][k], Q[k][j]) for k in range(3)) for j in range(3))
        for i in range(3))


def m_add(P, Q):
    return tuple(tuple(r_add(P[i][j], Q[i][j]) for j in range(3)) for i in range(3))


def m_sub(P, Q):
    return tuple(tuple(r_sub(P[i][j], Q[i][j]) for j in range(3)) for i in range(3))


def m_scale(s, P):
    return tuple(tuple(r_mul(s, e) for e in row) for row in P)


def m_transpose(P):
    return tuple(tuple(P[j][i] for j in range(3)) for i in range(3))


def m_galois(P, k):
    return tuple(tuple(r_galois(e, k) for e in row) for row in P)


def m_trace(P):
    return r_add(r_add(P[0][0], P[1][1]), P[2][2])


def m_minor(P, r0, r1, c0, c1):
    return r_sub(r_mul(P[r0][c0], P[r1][c1]), r_mul(P[r0][c1], P[r1][c0]))


def m_det(P):
    return r_add(
        r_sub(r_mul(P[0][0], m_minor(P, 1, 2, 1, 2)),
              r_mul(P[0][1], m_minor(P, 1, 2, 0, 2))),
        r_mul(P[0][2], m_minor(P, 1, 2, 0, 1)))


def m_e2(P):
    """Second elementary symmetric function of the eigenvalues."""
    return r_add(r_add(m_minor(P, 0, 1, 0, 1), m_minor(P, 0, 2, 0, 2)),
                 m_minor(P, 1, 2, 1, 2))


def m_adj(P):
    """Adjugate; it is the inverse when det P = 1."""
    return tuple(
        tuple(r_sub(r_mul(P[(j + 1) % 3][(i + 1) % 3], P[(j + 2) % 3][(i + 2) % 3]),
                    r_mul(P[(j + 1) % 3][(i + 2) % 3], P[(j + 2) % 3][(i + 1) % 3]))
              for j in range(3))
        for i in range(3))


def m_pow(P, n):
    R = I3
    for _ in range(n):
        R = m_mul(R, P)
    return R


def m_height(P):
    return max(abs(c) for row in P for e in row for c in e)


def cayley_hamilton_ok(P):
    e1, e2, e3 = m_trace(P), m_e2(P), m_det(P)
    P2 = m_mul(P, P)
    P3 = m_mul(P2, P)
    R = m_add(m_sub(P3, m_scale(e1, P2)), m_sub(m_scale(e2, P), m_scale(e3, I3)))
    return R == O3


def element_order(P, limit):
    R = P
    for n in range(1, limit + 1):
        if R == I3:
            return n
        R = m_mul(R, P)
    return None


def distinct_powers(P, n):
    seen = set()
    R = I3
    for _ in range(n):
        seen.add(R)
        R = m_mul(R, P)
    return len(seen)


# ---------------------------------------------------------------------------
# Traces of determinant-one matrices of order dividing 5
# ---------------------------------------------------------------------------

SPECTRA = [(e0, e1, e2)
           for e0 in range(N)
           for e1 in range(e0, N)
           for e2 in range(e1, N)
           if (e0 + e1 + e2) % N == 0]
T = [r_sum(r_zpow(e) for e in sp) for sp in SPECTRA]
T_INDEX = {t: i for i, t in enumerate(T)}
NT = len(T)
CJ = [T_INDEX.get(r_conj(t)) for t in T]


def profile_str(s):
    if s is None:
        return "outside T^4"
    return "(" + ",".join("t%d" % i for i in s) + ")"


def embed8(s):
    x, y, u, v = (T[i] for i in s)
    return (x, r_conj(x), y, r_conj(y), u, r_conj(u), v, r_conj(v))


# ---------------------------------------------------------------------------
# Nielsen moves
#   four-trace profile (x, y, u, v) = (tr A, tr B, tr AB, tr AB^-1), indices into T
#   eight-trace vector (tr A, tr A^-1, tr B, tr B^-1, tr AB, tr (AB)^-1,
#                       tr AB^-1, tr (AB^-1)^-1), ring elements
#   matrix pair (A, A^-1, B, B^-1)
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def transvection_value(x, y, u, v):
    """tr A^2 B = tr A tr AB - tr A^-1 tr B + tr A^-1 B with conjugate inverse traces."""
    return r_add(r_sub(r_mul(T[x], T[u]), r_mul(T[CJ[x]], T[y])), T[CJ[v]])


def mv_swap(s):
    x, y, u, v = s
    return (y, x, u, CJ[v])


def mv_inv_a(s):
    x, y, u, v = s
    return (CJ[x], y, CJ[v], CJ[u])


def mv_inv_b(s):
    x, y, u, v = s
    return (x, CJ[y], v, u)


def mv_transvect(s):
    x, y, u, v = s
    w = T_INDEX.get(transvection_value(x, y, u, v))
    if w is None:
        return None
    return (x, u, w, CJ[y])


def g_swap(t):
    x, xi, y, yi, u, ui, v, vi = t
    return (y, yi, x, xi, u, ui, vi, v)


def g_inv_a(t):
    x, xi, y, yi, u, ui, v, vi = t
    return (xi, x, y, yi, vi, v, ui, u)


def g_inv_b(t):
    x, xi, y, yi, u, ui, v, vi = t
    return (x, xi, yi, y, v, vi, u, ui)


def g_transvect(t):
    x, xi, y, yi, u, ui, v, vi = t
    w = r_add(r_sub(r_mul(x, u), r_mul(xi, y)), vi)
    wi = r_add(r_sub(r_mul(xi, ui), r_mul(x, yi)), v)
    return (x, xi, u, ui, w, wi, yi, y)


def pm_swap(p):
    A, Ai, B, Bi = p
    return (B, Bi, A, Ai)


def pm_inv_a(p):
    A, Ai, B, Bi = p
    return (Ai, A, B, Bi)


def pm_inv_b(p):
    A, Ai, B, Bi = p
    return (A, Ai, Bi, B)


def pm_transvect(p):
    A, Ai, B, Bi = p
    return (A, Ai, m_mul(A, B), m_mul(Bi, Ai))


MOVES = (
    ("(A,B)->(B,A)", mv_swap, g_swap, pm_swap),
    ("(A,B)->(A^-1,B)", mv_inv_a, g_inv_a, pm_inv_a),
    ("(A,B)->(A,B^-1)", mv_inv_b, g_inv_b, pm_inv_b),
    ("(A,B)->(A,AB)", mv_transvect, g_transvect, pm_transvect),
)
MOVE_NAMES = ("swap", "invert A", "invert B", "transvect")


def pair_traces8(p):
    A, Ai, B, Bi = p
    return (m_trace(A), m_trace(Ai), m_trace(B), m_trace(Bi),
            m_trace(m_mul(A, B)), m_trace(m_mul(Bi, Ai)),
            m_trace(m_mul(A, Bi)), m_trace(m_mul(B, Ai)))


def pair_state4(p):
    t = pair_traces8(p)
    s = tuple(T_INDEX.get(t[i]) for i in (0, 2, 4, 6))
    return None if None in s else s


def nielsen_orbits(states):
    remaining = set(states)
    orbits = []
    while remaining:
        start = min(remaining)
        comp = {start}
        stack = [start]
        while stack:
            cur = stack.pop()
            for _, mv, _, _ in MOVES:
                nxt = mv(cur)
                if nxt is not None and nxt not in comp:
                    comp.add(nxt)
                    stack.append(nxt)
        orbits.append(comp)
        remaining -= comp
    return orbits


def move_sequence(seed, length):
    """Deterministic pseudo-random move indices, weighted towards transvections."""
    table = (0, 1, 2, 3, 3, 3)
    state = seed
    out = []
    for _ in range(length):
        state = (1103515245 * state + 12345) % 2147483648
        out.append(table[(state >> 16) % len(table)])
    return out


def nielsen_walk(A, B, seq, order_check):
    pair = (A, m_adj(A), B, m_adj(B))
    t8 = pair_traces8(pair)
    s4 = pair_state4(pair)
    ok8 = True
    ok4 = s4 is not None
    seen = set(pair)
    for mi in seq:
        _, mv, g, pm = MOVES[mi]
        pair = pm(pair)
        t8 = g(t8)
        if pair_traces8(pair) != t8:
            ok8 = False
        if s4 is not None:
            s4 = mv(s4)
            if s4 is None or pair_state4(pair) != s4:
                ok4 = False
                s4 = None
        seen.update(pair)
    ok5 = True
    if order_check:
        ok5 = all(m_pow(P, 5) == I3 for P in seen)
    height = max(m_height(P) for P in seen)
    return ok8, ok4, ok5, len(seen), height


# ---------------------------------------------------------------------------
# Explicit pairs and words
# ---------------------------------------------------------------------------

WORDS = ("a", "b", "ab", "aB", "aab", "abb", "aaB", "aBB",
         "aabab", "aBaBB", "aaabaab", "aBBaBBB")

DIAG_SAMPLES = (((1, 1, 3), (2, 4, 4)), ((0, 1, 4), (1, 2, 2)),
                ((1, 4, 0), (2, 2, 1)), ((0, 2, 3), (3, 3, 4)))


def q_of(k):
    """q_k = 1 + z^k + z^-k."""
    return r_add(ONE, r_add(r_zpow(k), r_zpow(-k)))


def make_A(k):
    return m_diag(r_zpow(k), r_zpow(-k), ONE)


def make_B(q, transpose=False):
    nq = r_neg(q)
    M = ((ZERO, ONE, ZERO), (nq, ZERO, ONE), (nq, ZERO, q))
    return m_transpose(M) if transpose else M


def generators(A, B):
    """Lower case letters are generators, upper case letters their inverses."""
    return {"a": A, "A": m_adj(A), "b": B, "B": m_adj(B)}


def word_matrix(word, gens):
    R = I3
    for ch in word:
        R = m_mul(R, gens[ch])
    return R


def word_inverse(word):
    return "".join(ch.swapcase() for ch in reversed(word))


def generic_pair():
    z = r_zpow(1)
    U1 = ((ONE, z, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE))
    L1 = ((ONE, ZERO, ZERO), (ONE, ONE, ZERO), (ZERO, ZERO, ONE))
    U2 = ((ONE, ZERO, r_sub(ONE, z)), (ZERO, ONE, r_zpow(3)), (ZERO, ZERO, ONE))
    L2 = ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (r_zpow(2), r_int(2), ONE))
    return m_mul(U1, L1), m_mul(L2, U2)


# ---------------------------------------------------------------------------
# Sections
# ---------------------------------------------------------------------------

def section_spectra():
    print("1. Traces of determinant-one 3x3 matrices M with M^5 = I")
    check("there are seven spectra {z^i, z^j, z^k} with i + j + k = 0 mod 5",
          NT == 7, "%d spectra" % NT)
    check("distinct spectra have distinct traces", len(T_INDEX) == NT)
    e2_ok = all(
        r_sum(r_zpow(sp[i] + sp[j]) for i, j in ((0, 1), (0, 2), (1, 2))) == r_conj(t)
        for sp, t in zip(SPECTRA, T))
    check("e2 of every spectrum is the conjugate of its trace, "
          "so tr M^-1 = conj tr M", e2_ok)
    check("conjugation z -> z^-1 is an involution of the seven traces",
          None not in CJ and all(CJ[CJ[i]] == i for i in range(NT)))
    for i in range(NT):
        print("     t%d = %-14s spectrum %-16s conj = t%s"
              % (i, r_str(T[i]), spectrum_str(SPECTRA[i]), CJ[i]))
    count("admissible traces", NT)
    orbits = {frozenset(T_INDEX[r_galois(T[i], k)] for k in (1, 2, 3, 4))
              for i in range(NT)}
    count("Galois orbit sizes on the traces", sorted(len(o) for o in orbits))


def section_moves():
    print()
    print("2. Nielsen moves on (x, y, u, v) = (tr A, tr B, tr AB, tr AB^-1); w* = conj w")
    print("     Cayley-Hamilton with det A = 1: A^2 = x A - x* I + A^-1, so")
    print("     tr A^2 B = x u - x* y + tr A^-1 B, and tr A^-1 B = tr (AB^-1)^-1 = v*")
    print("     (A,B) -> (B,A)    : (y, x, u, v*)")
    print("     (A,B) -> (A^-1,B) : (x*, y, v*, u*)")
    print("     (A,B) -> (A,B^-1) : (x, y*, v, u)")
    print("     (A,B) -> (A,AB)   : (x, u, x u - x* y + v*, y*)")
    states = list(product(range(NT), repeat=4))
    ok = True
    leaving = 0
    for s in states:
        e = embed8(s)
        for _, mv, g, _ in MOVES:
            t = mv(s)
            ge = g(e)
            if t is not None:
                if embed8(t) != ge:
                    ok = False
            else:
                leaving += 1
                if (ge[0:2] != e[0:2] or ge[2:4] != e[4:6]
                        or ge[6:8] != (e[3], e[2])
                        or ge[4] in T_INDEX or ge[5] != r_conj(ge[4])):
                    ok = False
    check("on all 7^4 profiles the four-trace moves agree with the general "
          "eight-trace moves under inverse trace = conjugate", ok)
    count("profile-move evaluations", len(states) * len(MOVES))
    count("profiles whose transvection trace leaves the seven traces", leaving)


def section_prune():
    print()
    print("3. Pruning the 7^4 profiles to the largest Nielsen-closed set")
    alive = set(product(range(NT), repeat=4))
    sizes = [len(alive)]
    while True:
        dead = set()
        for s in alive:
            for _, mv, _, _ in MOVES:
                t = mv(s)
                if t is None or t not in alive:
                    dead.add(s)
                    break
        if not dead:
            break
        alive -= dead
        sizes.append(len(alive))
    count("candidate profiles", sizes[0])
    count("profiles after each pruning round", " -> ".join(str(n) for n in sizes))
    count("pruning rounds that removed profiles", len(sizes) - 1)
    count("surviving profiles", len(alive))
    check("the survivors are closed under every move",
          all(mv(s) in alive for s in alive for _, mv, _, _ in MOVES))
    check("every move permutes the survivors",
          all(len({mv(s) for s in alive}) == len(alive) for _, mv, _, _ in MOVES))
    return alive


def section_diagonal(alive):
    print()
    print("4. Comparison with simultaneously diagonal pairs")
    triples = [(a0, a1, (-a0 - a1) % N) for a0 in range(N) for a1 in range(N)]
    diag = set()
    for a in triples:
        for b in triples:
            vals = (r_sum(r_zpow(e) for e in a),
                    r_sum(r_zpow(e) for e in b),
                    r_sum(r_zpow(a[i] + b[i]) for i in range(3)),
                    r_sum(r_zpow(a[i] - b[i]) for i in range(3)))
            diag.add(tuple(T_INDEX[v] for v in vals))
    count("diagonal exponent triples with det 1", len(triples))
    count("ordered diagonal pairs", len(triples) ** 2)
    count("distinct diagonal profiles", len(diag))
    check("the diagonal profiles are closed under every move",
          all(mv(s) in diag for s in diag for _, mv, _, _ in MOVES))
    check("every diagonal profile survives", diag <= alive)
    extra = sorted(alive - diag)
    c1 = (T_INDEX[q_of(1)],) * 4
    c2 = (T_INDEX[q_of(2)],) * 4
    count("non-diagonal survivors", len(extra))
    check("the non-diagonal survivors are exactly the constant profiles of "
          "q = 1 + z + z^4 and q' = 1 + z^2 + z^3",
          set(extra) == {c1, c2} and c1 != c2,
          ", ".join(profile_str(s) for s in extra) or "none")
    for i in range(NT):
        c = (i,) * 4
        print("     constant profile of t%d: %s, %s"
              % (i, "survives" if c in alive else "pruned",
                 "diagonal" if c in diag else "not diagonal"))
    check("the surviving constant profiles are those of t0 (identity), q and q'",
          {i for i in range(NT) if (i,) * 4 in alive}
          == {T_INDEX[r_int(3)], T_INDEX[q_of(1)], T_INDEX[q_of(2)]})
    orbits = nielsen_orbits(alive)
    hist = {}
    for o in orbits:
        hist[len(o)] = hist.get(len(o), 0) + 1
    count("Nielsen orbits among survivors", len(orbits))
    count("orbit sizes (size x number)",
          ", ".join("%d x%d" % (n, hist[n]) for n in sorted(hist)))


def section_explicit(alive):
    print()
    print("5. A = diag(z^k, z^-k, 1), B = [[0,1,0],[-q,0,1],[-q,0,q]] and its "
          "transpose, q = 1 + z^k + z^-k")
    checked = 0
    for k in (1, 2, 3, 4):
        q = q_of(k)
        for transpose in (False, True):
            tag = "k=%d, %s" % (k, "B^T" if transpose else "B")
            A = make_A(k)
            B = make_B(q, transpose)
            gens = generators(A, B)
            Ai, Bi = gens["A"], gens["B"]
            roots = (ONE, r_zpow(k), r_zpow(-k))
            e1r = r_sum(roots)
            e2r = r_sum(r_mul(roots[i], roots[j])
                        for i, j in ((0, 1), (0, 2), (1, 2)))
            check_all(tag + ": basic identities", [
                ("Galois image of the k=1 pair",
                 A == m_galois(make_A(1), k)
                 and B == m_galois(make_B(q_of(1), transpose), k)),
                ("q^2 = q + 1", r_mul(q, q) == r_add(q, ONE)),
                ("det A = det B = 1", m_det(A) == ONE and m_det(B) == ONE),
                ("adjugates invert", m_mul(A, Ai) == I3 and m_mul(B, Bi) == I3),
                ("char polys (x-1)(x-z^k)(x-z^-k)",
                 all(m_trace(M) == e1r and m_e2(M) == e2r for M in (A, B))),
                ("Cayley-Hamilton", cayley_hamilton_ok(A) and cayley_hamilton_ok(B)),
                ("M^2 = (tr M) M - (tr M^-1) I + M^-1",
                 all(m_mul(M, M) == m_add(m_sub(m_scale(m_trace(M), M),
                                                m_scale(m_trace(Mi), I3)), Mi)
                     for M, Mi in ((A, Ai), (B, Bi)))),
                ("AB != BA", m_mul(A, B) != m_mul(B, A)),
            ])

            pair = (A, Ai, B, Bi)
            const8 = (q,) * 8
            s4 = pair_state4(pair)
            check(tag + ": the eight traces of A, B, AB, AB^-1 and inverses all "
                  "equal q, a vector fixed by every move",
                  pair_traces8(pair) == const8
                  and all(g(const8) == const8 for _, _, g, _ in MOVES)
                  and s4 in alive,
                  "profile " + profile_str(s4))

            good = 0
            rows = []
            for w in WORDS:
                W = word_matrix(w, gens)
                Wi = word_matrix(word_inverse(w), gens)
                tw = m_trace(W)
                order = element_order(W, 30)
                conds = (m_mul(W, Wi) == I3,
                         m_det(W) == ONE,
                         tw == q,
                         m_trace(Wi) == r_conj(tw),
                         m_e2(W) == m_trace(Wi),
                         cayley_hamilton_ok(W),
                         m_pow(W, 5) == I3,
                         order == 5)
                if all(conds):
                    good += 1
                rows.append((w, tw, order, distinct_powers(W, 10), m_height(W)))
                checked += 1
            check(tag + ": the twelve test words satisfy det W = 1, tr W = q, "
                  "tr W^-1 = conj tr W = e2(W), W^5 = I and W != I",
                  good == len(WORDS), "%d/%d words" % (good, len(WORDS)))
            if k == 1 and not transpose:
                print("     %-9s %-14s %-6s %-6s %s"
                      % ("word", "trace", "order", "|<W>|", "max|coeff|"))
                for w, tw, order, nd, h in rows:
                    print("     %-9s %-14s %-6s %-6d %d"
                          % (w, r_str(tw), order, nd, h))

            M = word_matrix("aabb", gens)
            tm = m_trace(M)
            claimed = r_add(r_int(2), r_mul(r_int(2), q))
            ab = r_over_q(tm, q)
            form = ("%d + %d q" % ab) if ab is not None else "not in Z + Z q"
            if tm == claimed:
                detail = "computed %s = %s" % (r_str(tm), form)
            else:
                detail = ("claimed value is off; correct tr(A^2 B^2) = %s = %s"
                          % (r_str(tm), form))
            check(tag + ": tr(A^2 B^2) = 2 + 2q", tm == claimed, detail)
            # The four embeddings contain both 3 + sqrt(5) and 3 - sqrt(5).
            offset = r_sub(tm, r_int(3))
            conjugate = r_galois(tm, 2)
            check(tag + ": one embedding of tr(A^2 B^2) exceeds 3",
                  tm not in T_INDEX and m_pow(M, 5) != I3
                  and r_mul(offset, offset) == r_int(5)
                  and r_add(tm, conjugate) == r_int(6) and tm != conjugate)
    count("word fifth powers verified (8 pairs x 12 words)", checked)
    print("     The constant eight-trace vector is fixed by every move, so every "
          "primitive element has trace and inverse trace q,")
    print("     spectrum {1, z^k, z^-k} with distinct eigenvalues, and order exactly 5.")


def section_walks():
    print()
    print("6. Nielsen walks on matrices against the derived trace moves")
    seq = move_sequence(20261206, 40)
    count("moves per walk", ", ".join("%s x%d" % (MOVE_NAMES[i], seq.count(i))
                                       for i in range(len(MOVES))))
    for k, transpose in ((1, False), (1, True), (2, False)):
        A, B = make_A(k), make_B(q_of(k), transpose)
        ok8, ok4, ok5, seen, height = nielsen_walk(A, B, seq, True)
        check("k=%d, %s: traces follow both move tables and every visited basis "
              "element has fifth power I" % (k, "B^T" if transpose else "B"),
              ok8 and ok4 and ok5,
              "%d distinct primitive images, max |coeff| %d" % (seen, height))
    for a, b in DIAG_SAMPLES:
        A = m_diag(*(r_zpow(e) for e in a))
        B = m_diag(*(r_zpow(e) for e in b))
        ok8, ok4, ok5, seen, _ = nielsen_walk(A, B, seq, True)
        check("diagonal pair %s, %s: traces follow both move tables"
              % (spectrum_str(a), spectrum_str(b)), ok8 and ok4 and ok5,
              "%d distinct primitive images" % seen)
    G, H = generic_pair()
    ok8, _, _, seen, height = nielsen_walk(G, H, seq, False)
    check("generic pair of infinite order: traces follow the eight-trace moves",
          ok8, "%d distinct images, max |coeff| %d" % (seen, height))


def section_controls(alive):
    print()
    print("7. Negative controls")
    for ka, kq in ((1, 2), (2, 1)):
        A = make_A(ka)
        q = q_of(kq)
        B = make_B(q)
        gens = generators(A, B)
        s4 = pair_state4((A, gens["A"], B, gens["B"]))
        W = word_matrix("abb", gens)
        tw = m_trace(W)
        passing = sum(1 for w in WORDS if m_pow(word_matrix(w, gens), 5) == I3)
        tag = "A = diag(z^%d, z^-%d, 1) with B built from q = %s" % (ka, ka, r_str(q))
        check(tag + ": det B = 1 and A^5 = B^5 = I",
              m_det(B) == ONE and m_pow(A, 5) == I3 and m_pow(B, 5) == I3)
        check(tag + ": its profile is pruned", s4 is not None and s4 not in alive,
              "profile " + profile_str(s4))
        check(tag + ": primitive word abb has trace outside T and (A B^2)^5 != I",
              tw not in T_INDEX and m_pow(W, 5) != I3 and passing < len(WORDS),
              "tr(A B^2) = %s; %d/%d test words satisfy W^5 = I"
              % (r_str(tw), passing, len(WORDS)))

    G, H = generic_pair()
    Gi = m_adj(G)
    Hi = m_adj(H)
    tg = m_trace(G)
    check("generic G = [[1+z, z, 0], [1, 1, 0], [0, 0, 1]]: det 1, yet "
          "tr G^-1 != conj tr G, tr G outside T and G^5 != I",
          m_det(G) == ONE and m_mul(G, Gi) == I3 and m_trace(Gi) != r_conj(tg)
          and tg not in T_INDEX and m_pow(G, 5) != I3,
          "tr G = %s, tr G^-1 = %s, conj tr G = %s"
          % (r_str(tg), r_str(m_trace(Gi)), r_str(r_conj(tg))))
    lhs = m_trace(m_mul(m_mul(G, G), H))
    rhs = r_add(r_sub(r_mul(tg, m_trace(m_mul(G, H))),
                      r_mul(m_trace(Gi), m_trace(H))),
                m_trace(m_mul(Gi, H)))
    check("the general identity tr G^2 H = tr G tr GH - tr G^-1 tr H + tr G^-1 H "
          "holds on the generic pair",
          m_det(H) == ONE and m_mul(H, Hi) == I3 and lhs == rhs)

    q = q_of(1)
    Bp = ((ZERO, ONE, ZERO), (r_neg(q), ZERO, ONE), (r_sub(ONE, q), ZERO, q))
    dp = m_det(Bp)
    check("perturbed B with entry (3,1) = 1 - q has det %s != 1 and B^5 != I"
          % r_str(dp), dp != ONE and m_pow(Bp, 5) != I3)


def main():
    section_spectra()
    section_moves()
    alive = section_prune()
    section_diagonal(alive)
    section_explicit(alive)
    section_walks()
    section_controls(alive)
    print()
    print("Counts")
    for label, value in COUNTS:
        print("  %s: %s" % (label, value))
    print()
    if FAILED:
        print("%d of %d checks FAILED" % (len(FAILED), TALLY["checks"]))
        for label in FAILED:
            print("  - " + label)
        return 1
    print("all %d checks passed" % TALLY["checks"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
