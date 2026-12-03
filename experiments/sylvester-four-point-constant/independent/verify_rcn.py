#!/usr/bin/env python3
"""Standalone exact verifier for straight-line drawings of the complete graph K_n.

Input: a text file (optionally xz-compressed, detected by its magic bytes)
holding the integer n followed by n integer pairs x y. Tokens are ASCII
integers separated by whitespace and/or commas; anything else is rejected.
Integers have arbitrary size. Every decision uses exact integer arithmetic.
Floating point is used only to choose a starting order for a sort whose
result is then certified exactly, so it never affects a reported value.

For each input the program certifies:

1. The points are pairwise distinct.
2. General position (no three collinear), by two independent exact methods:
   (a) sort: for each pivot p, the vectors q - p are folded into the
       half-open upper half-plane H = {y > 0} or {y = 0, x > 0} and sorted
       by direction. The check then requires every consecutive pair to have
       a strictly positive cross product. That proves all n - 1 folded
       directions are distinct, so no two other points are collinear with p.
   (b) hash: for each pivot p, each vector q - p is reduced to its primitive
       folded direction (x/g, y/g) with g = gcd(x, y). Pairs sharing a
       primitive direction are exactly the collinear triples through p. The
       sum over pivots of such pairs is 3 times the exact number of
       degenerate triples (coincident points included).
3. The exact number of crossing pairs of edges, from the identity below.
   For each ordered pair (p, q) the value L(p, q) is computed by two
   independent methods, required to agree for every pair:
   (A) a rotating pointer over the full angular order around p;
   (B) prefix counts over the folded order with the fold signs.
   In addition, for a few pseudo-random q per pivot, L(p, q) is recounted
   directly by testing every point. Every pivot must satisfy
   sum_q L(p, q) = C(n-1, 2). For odd n the total must have the parity of
   C(n,4) (Kleitman's parity theorem for good drawings of K_n).

Identity. For n points P in general position and p != q let
L(p, q) = #{r : orient(p, q, r) > 0}, the points strictly left of p->q. Then

    cr(P) = C(n,4) - n*C(n-1,3) + sum over ordered p != q of C(L(p,q), 2).

Proof. In general position two edges cross iff their four endpoints are
distinct and in convex position and the edges are the diagonals of that
quadrilateral; edges sharing an endpoint meet only there. So cr(P) is the
number of 4-subsets in convex position. A 4-subset is non-convex iff exactly
one of its points lies inside the triangle of the other three. Fix p. A
triangle on P minus p that avoids p lies in an open half-plane bounded by a
line through p, and exactly one of its vertices q (the most clockwise seen
from p) has the other two strictly left of p->q. A triangle with such a
vertex q meets the line pq only at q, so it avoids p. Hence exactly
C(n-1,3) - sum_q C(L(p,q),2) triangles contain p. Summing over p counts the
non-convex 4-subsets.

The self test compares everything with a definition-level brute force that
enumerates every pair of disjoint edges and tests proper intersection. It
also requires both general-position checks to reject exactly the degenerate
inputs, including collinear and coincident points at 700-digit scale and
inside tiny clusters where floating point cannot separate directions.

Usage:
    python3 -I verify_rcn.py [--jobs N] [--direct-per-pivot K] FILE [FILE2]
    python3 -I verify_rcn.py --selftest
With two files the program prints the crossing count difference
FILE - FILE2 when both pass and have the same n.

Exit status: 0 all checks passed; 1 an input is degenerate; 2 usage or
input error; 3 internal disagreement or failed self test.
"""

import argparse
import hashlib
import lzma
import math
import multiprocessing
import os
import random
import re
import sys
from collections import Counter

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

MAX_TOKEN_DIGITS = 200_000
TOKEN_RE = re.compile(rb"[+-]?[0-9]+")
SEP_RE = re.compile(rb"[ \t\n\r\f\v,]+")
XZ_MAGIC = b"\xfd7zXZ\x00"


# ---------------------------------------------------------------------------
# Input
# ---------------------------------------------------------------------------

class InputError(Exception):
    pass


def parse_points(data):
    """Parse b"n x1 y1 ... xn yn" into two lists of ints."""
    body = data.strip(b" \t\n\r\f\v")
    if not body:
        raise InputError("empty input")
    tokens = SEP_RE.split(body)
    for i, tok in enumerate(tokens):
        if len(tok) > MAX_TOKEN_DIGITS or not TOKEN_RE.fullmatch(tok):
            raise InputError("token %d is not an ASCII integer: %r" % (i, tok[:40]))
    n = int(tokens[0])
    if n < 1:
        raise InputError("n must be positive")
    if len(tokens) != 1 + 2 * n:
        raise InputError("n = %d needs %d coordinates, found %d" % (n, 2 * n, len(tokens) - 1))
    vals = [int(t) for t in tokens[1:]]
    return vals[0::2], vals[1::2]


def load_file(path):
    with open(path, "rb") as f:
        raw = f.read()
    data = lzma.decompress(raw) if raw.startswith(XZ_MAGIC) else raw
    return raw, data


# ---------------------------------------------------------------------------
# Per-pivot computation
# ---------------------------------------------------------------------------

def approx_angle(x, y):
    """Approximate direction of a nonzero folded vector (used only as a hint)."""
    b = max(x.bit_length(), y.bit_length())
    sh = b - 60 if b > 60 else 0
    return math.atan2(float(y >> sh), float(x >> sh))


def pivot_scan(X, Y, p, presort="float", direct_qs=(), use_hash=True):
    """All exact per-pivot quantities for pivot p. See the module docstring."""
    n = len(X)
    m = n - 1
    px, py = X[p], Y[p]
    vx = [X[i] - px for i in range(n) if i != p]
    vy = [Y[i] - py for i in range(n) if i != p]
    out = {"p": p, "flag": False, "hash_pairs": None, "sA": 0, "sB": 0, "sumL": 0,
           "mismatch": 0, "direct": 0, "direct_fail": 0, "unsorted": 0}

    zero = sum(1 for x, y in zip(vx, vy) if x == 0 and y == 0)

    # (2b) primitive-direction hashing; independent of everything below.
    if use_hash:
        groups = Counter()
        for x, y in zip(vx, vy):
            if x == 0 and y == 0:
                continue
            if y < 0 or (y == 0 and x < 0):
                x, y = -x, -y
            g = math.gcd(x, y)
            groups[(x // g, y // g)] += 1
        out["hash_pairs"] = (sum(c * (c - 1) // 2 for c in groups.values())
                             + zero * (m - zero) + zero * (zero - 1) // 2)

    if zero:
        out["flag"] = True
        return out

    # (2a) fold into H and sort by direction.
    s = [1 if (y > 0 or (y == 0 and x > 0)) else -1 for x, y in zip(vx, vy)]
    ux = [x if t > 0 else -x for x, t in zip(vx, s)]
    uy = [y if t > 0 else -y for y, t in zip(vy, s)]
    if presort == "float":
        keys = [approx_angle(x, y) for x, y in zip(ux, uy)]
        order = sorted(range(m), key=keys.__getitem__)
    elif presort == "reverse":
        keys = [approx_angle(x, y) for x, y in zip(ux, uy)]
        order = sorted(range(m), key=keys.__getitem__, reverse=True)
    elif presort == "shuffle":
        order = list(range(m))
        random.Random(p).shuffle(order)
    else:
        raise ValueError(presort)
    # Exact insertion sort: correct from any starting order; fast when the
    # starting order is nearly sorted. "a before b" iff cross(u_a, u_b) > 0.
    for t in range(1, m):
        a = order[t]
        xa, ya = ux[a], uy[a]
        u = t - 1
        while u >= 0:
            b = order[u]
            if xa * uy[b] > ya * ux[b]:
                order[u + 1] = b
                u -= 1
            else:
                break
        order[u + 1] = a
    # Certificate: consecutive folded directions strictly increase.
    for t in range(m - 1):
        a, b = order[t], order[t + 1]
        lhs, rhs = ux[a] * uy[b], uy[a] * ux[b]
        if lhs == rhs:
            out["flag"] = True
            return out
        if lhs < rhs:
            out["unsorted"] += 1
    if out["unsorted"]:
        return out

    # (B) L from prefix counts: cross(v_q, v_r) = s_q s_r cross(u_q, u_r), and
    # cross(u_q, u_r) > 0 iff r comes after q in the folded order.
    LB = [0] * m
    plus_total = sum(1 for t in s if t > 0)
    minus_total = m - plus_total
    plus_before = minus_before = 0
    for a in order:
        if s[a] > 0:
            LB[a] = (plus_total - plus_before - 1) + minus_before
            plus_before += 1
        else:
            LB[a] = (minus_total - minus_before - 1) + plus_before
            minus_before += 1

    # (A) L from a rotating pointer over the full angular order
    # (directions in [0, pi) in folded order, then [pi, 2pi) in folded order).
    full = [a for a in order if s[a] > 0] + [a for a in order if s[a] < 0]
    LA = [0] * m
    j = 1
    for i in range(m):
        a = full[i]
        xa, ya = vx[a], vy[a]
        if j < i + 1:
            j = i + 1
        while j < i + m:
            b = full[j % m]
            if xa * vy[b] > ya * vx[b]:
                j += 1
            else:
                break
        LA[a] = j - i - 1

    out["sA"] = sum(L * (L - 1) // 2 for L in LA)
    out["sB"] = sum(L * (L - 1) // 2 for L in LB)
    out["sumL"] = sum(LA)
    out["mismatch"] = sum(1 for la, lb in zip(LA, LB) if la != lb)

    # Direct recount of L(p, q) for the requested q.
    for q in direct_qs:
        k = q if q < p else q - 1
        xa, ya = vx[k], vy[k]
        L = sum(1 for r in range(m) if xa * vy[r] > ya * vx[r])
        out["direct"] += 1
        out["direct_fail"] += (L != LA[k])
    return out


def direct_targets(n, p, count, seed):
    others = [q for q in range(n) if q != p]
    count = min(count, len(others))
    return tuple(random.Random(seed * 1_000_003 + p).sample(others, count))


_W = {}


def _worker_init(X, Y, presort, use_hash):
    _W.update(X=X, Y=Y, presort=presort, use_hash=use_hash)


def _worker(task):
    p, qs = task
    return pivot_scan(_W["X"], _W["Y"], p, _W["presort"], qs, _W["use_hash"])


def analyze_points(X, Y, jobs=1, presort="float", direct_per_pivot=2, seed=1, use_hash=True):
    n = len(X)
    tasks = [(p, direct_targets(n, p, direct_per_pivot, seed)) for p in range(n)]
    if jobs > 1 and n > 64:
        try:
            ctx = multiprocessing.get_context("fork")
        except ValueError:
            ctx = multiprocessing.get_context()
        with ctx.Pool(jobs, initializer=_worker_init, initargs=(X, Y, presort, use_hash)) as pool:
            results = list(pool.imap_unordered(_worker, tasks, chunksize=4))
    else:
        results = [pivot_scan(X, Y, p, presort, qs, use_hash) for p, qs in tasks]
    results.sort(key=lambda r: r["p"])

    S = {"n": n, "distinct": len(set(zip(X, Y))) == n,
         "pivot_flags": [r["flag"] for r in results]}
    S["flagged_pivots"] = sum(S["pivot_flags"])
    if use_hash:
        hp = sum(r["hash_pairs"] for r in results)
        S["hash_pairs_mod3"] = hp % 3
        S["degenerate_triples_hash"] = hp // 3
    S["unsorted"] = sum(r["unsorted"] for r in results)
    S["mismatch"] = sum(r["mismatch"] for r in results)
    S["direct"] = sum(r["direct"] for r in results)
    S["direct_fail"] = sum(r["direct_fail"] for r in results)
    expect_sumL = math.comb(n - 1, 2)
    S["sumL_bad"] = sum(1 for r in results if not r["flag"] and r["sumL"] != expect_sumL)
    S["binom_n_4"] = math.comb(n, 4)
    base = math.comb(n, 4) - n * math.comb(n - 1, 3)
    S["crA"] = base + sum(r["sA"] for r in results)
    S["crB"] = base + sum(r["sB"] for r in results)
    return S


# ---------------------------------------------------------------------------
# Command-line analysis
# ---------------------------------------------------------------------------

def report(path, args):
    """Prints the certificate for one file and returns (status, n, crossings)."""
    print("== input %s ==" % path)
    try:
        raw, data = load_file(path)
        X, Y = parse_points(data)
    except (OSError, lzma.LZMAError, InputError) as e:
        print("error=%s" % e)
        print("status=INPUT_ERROR")
        return 2, None, None
    n = len(X)
    print("sha256_of_file=%s" % hashlib.sha256(raw).hexdigest())
    print("sha256_of_text=%s" % hashlib.sha256(data).hexdigest())
    print("n=%d" % n)
    digits = max(len(str(abs(v))) for v in X + Y)
    print("max_coordinate_decimal_digits=%d" % digits)

    S = analyze_points(X, Y, jobs=args.jobs, direct_per_pivot=args.direct_per_pivot,
                       seed=args.seed, use_hash=not args.no_hash)
    print("distinct_points=%s" % ("yes" if S["distinct"] else "NO"))
    print("general_position_sort=%s (pivots on a line with two other points: %d of %d)"
          % ("yes" if S["flagged_pivots"] == 0 else "NO", S["flagged_pivots"], n))
    if not args.no_hash:
        print("degenerate_triples_hash=%d (all %d triples, each examined at all 3 pivots)"
              % (S["degenerate_triples_hash"], math.comb(n, 3)))

    degenerate = (not S["distinct"]) or S["flagged_pivots"] > 0
    problems = []
    if not args.no_hash:
        if S["hash_pairs_mod3"]:
            problems.append("hash pair count not divisible by 3")
        if (S["degenerate_triples_hash"] > 0) != degenerate:
            problems.append("sort and hash general-position checks disagree")
    if S["unsorted"]:
        problems.append("sort certificate failed")
    if not degenerate:
        if S["mismatch"]:
            problems.append("methods A and B disagree on %d values of L" % S["mismatch"])
        if S["sumL_bad"]:
            problems.append("sum of L wrong at %d pivots" % S["sumL_bad"])
        if S["direct_fail"]:
            problems.append("direct recount disagrees on %d of %d pairs" % (S["direct_fail"], S["direct"]))
        if S["crA"] != S["crB"]:
            problems.append("crossing totals A and B disagree")
        if not 0 <= S["crA"] <= S["binom_n_4"]:
            problems.append("crossing count outside [0, C(n,4)]")
        # Kleitman's parity theorem: for odd n every good drawing of K_n has
        # the parity of the convex drawing, C(n,4).
        if n % 2 == 1 and (S["crA"] - S["binom_n_4"]) % 2:
            problems.append("odd n but crossing parity differs from C(n,4)")
        print("L_values_compared_A_vs_B=%d mismatches=%d" % (n * (n - 1), S["mismatch"]))
        print("L_values_recounted_directly=%d failures=%d" % (S["direct"], S["direct_fail"]))
        print("crossings_method_A=%d" % S["crA"])
        print("crossings_method_B=%d" % S["crB"])
        print("binom_n_4=%d" % S["binom_n_4"])
        print("crossings_over_binom_n_4=%.12f" % (S["crA"] / S["binom_n_4"]) if n >= 4 else "")
    for msg in problems:
        print("ERROR: " + msg)
    status = 3 if problems else (1 if degenerate else 0)
    print("status=%s" % {0: "PASS", 1: "DEGENERATE", 3: "INTERNAL_DISAGREEMENT"}[status])
    return status, n, (S["crA"] if status == 0 else None)


# ---------------------------------------------------------------------------
# Self test
# ---------------------------------------------------------------------------

def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def sign(v):
    return (v > 0) - (v < 0)


def brute(P):
    """Degenerate triples, per-point degeneracy flags, and (if none) the
    definition-level count of properly crossing pairs of disjoint edges."""
    n = len(P)
    T = 0
    flags = [False] * n
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                if orient(P[i], P[j], P[k]) == 0:
                    T += 1
                    flags[i] = flags[j] = flags[k] = True
    if T:
        return T, flags, None
    cr = 0
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(a + 1, n):
                for d in range(c + 1, n):
                    if c == b or d == b:
                        continue
                    if (sign(orient(P[a], P[b], P[c])) * sign(orient(P[a], P[b], P[d])) < 0 and
                            sign(orient(P[c], P[d], P[a])) * sign(orient(P[c], P[d], P[b])) < 0):
                        cr += 1
    return 0, flags, cr


class SelfTest:
    def __init__(self):
        self.failures = 0
        self.general = 0
        self.degenerate = 0

    def expect(self, cond, msg):
        if not cond:
            self.failures += 1
            print("SELFTEST FAILURE: " + msg)

    def case(self, label, P, presorts=("float",)):
        """Cross-checks every method on P. Returns (degenerate, crossings)."""
        n = len(P)
        X = [x for x, _ in P]
        Y = [y for _, y in P]
        T, bflags, bcr = brute(P)
        for presort in presorts:
            S = analyze_points(X, Y, presort=presort, direct_per_pivot=n - 1)
            tag = "%s (n=%d, presort=%s)" % (label, n, presort)
            self.expect(S["hash_pairs_mod3"] == 0 and S["degenerate_triples_hash"] == T,
                        "%s: hash degenerate triples %d, brute %d" % (tag, S["degenerate_triples_hash"], T))
            self.expect(S["pivot_flags"] == bflags, "%s: sort pivot flags differ from brute" % tag)
            self.expect(S["unsorted"] == 0, "%s: sort certificate failed" % tag)
            self.expect(S["distinct"] or T > 0, "%s: coincident points not degenerate" % tag)
            if T == 0:
                self.expect(S["crA"] == bcr and S["crB"] == bcr,
                            "%s: A %d, B %d, brute %d" % (tag, S["crA"], S["crB"], bcr))
                self.expect(S["mismatch"] == 0 and S["direct_fail"] == 0 and S["sumL_bad"] == 0,
                            "%s: L disagreement" % tag)
                self.expect(S["direct"] == n * (n - 1), "%s: not every L recounted" % tag)
                self.expect(n % 2 == 0 or (bcr - math.comb(n, 4)) % 2 == 0,
                            "%s: brute count violates the odd-n parity theorem" % tag)
        if T:
            self.degenerate += 1
        else:
            self.general += 1
        return T > 0, bcr


def selftest(seed):
    rng = random.Random(seed)
    st = SelfTest()
    big = 10 ** 700

    # Parser accepts exactly the documented format.
    parser_cases = [
        (b"3\n0 0\n1 0\n0 1\n", 3), (b"3 0,0 1,0 0,1", 3), (b"1\n+5 -7\r\n", 1),
        (b"1\n" + b"9" * 721 + b" -" + b"8" * 721 + b"\n", 1),
        (b"3\n0 0\n1 0\n", 0), (b"2\n0 0\n1 0\n5\n", 0), (b"1\n1.5 2\n", 0),
        (b"1\n1_000 2\n", 0), (b"1\n1e5 2\n", 0), (b"1\n--5 2\n", 0), (b"0\n", 0),
        (b"-3\n", 0), (b"", 0), (b"1\n\xd9\xa1 2\n", 0), (b"1\n3 4,\n", 0),
    ]
    for text, n in parser_cases:
        try:
            X, _ = parse_points(text)
            got = len(X)
        except InputError:
            got = 0
        st.expect(got == n, "parser case %r: got n=%d, expected %d" % (text[:30], got, n))

    # Hand-made sets with known answers.
    hand = [
        ("convex quadrilateral", [(0, 0), (4, 0), (4, 3), (0, 3)], False, 1),
        ("triangle with interior point", [(0, 0), (10, 0), (0, 10), (2, 2)], False, 0),
        ("horizontal triple, middle pivot", [(0, 0), (4, 0), (-7, 0), (1, 5), (2, -3)], True, None),
        ("vertical triple", [(0, 3), (0, 0), (0, -2), (5, 1)], True, None),
        ("coincident points", [(1, 1), (1, 1), (5, 0), (0, 5)], True, None),
        ("square with centre", [(0, 0), (2, 0), (2, 2), (0, 2), (1, 1)], True, None),
        ("far-apart diagonal triple", [(-9, -6), (3, 2), (30, 20), (1, 7)], True, None),
    ]
    for label, P, deg, cr in hand:
        got_deg, got_cr = st.case(label, P, presorts=("float", "reverse", "shuffle"))
        st.expect(got_deg == deg and (deg or got_cr == cr),
                  "%s: degenerate=%s crossings=%s" % (label, got_deg, got_cr))

    # Convex position on a parabola, at small and at 700-digit scale.
    for n in range(4, 25):
        for scale, off in ((1, (0, 0)), (big, (3 * big + 17, -5 * big + 1))):
            P = [(off[0] + i * scale, off[1] + i * i * scale) for i in range(n)]
            deg, cr = st.case("parabola", P)
            st.expect(not deg and cr == math.comb(n, 4), "parabola n=%d: %s %s" % (n, deg, cr))

    # Random sets: tiny grid (mostly degenerate) and a wider grid.
    for _ in range(1500):
        n = rng.randint(4, 9)
        st.case("tiny grid", [(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(n)])
    for _ in range(800):
        n = rng.randint(4, 10)
        st.case("wide grid", [(rng.randint(-1000, 1000), rng.randint(-1000, 1000)) for _ in range(n)])

    # 700-digit coordinates; planted collinear triples and exact near misses.
    for trial in range(150):
        n = rng.randint(5, 9)
        P = [(rng.randint(-big, big), rng.randint(-big, big)) for _ in range(n)]
        st.case("700-digit random", P)
        i, j, k = rng.sample(range(n), 3)
        P[k] = (2 * P[j][0] - P[i][0], 2 * P[j][1] - P[i][1])
        st.expect(st.case("700-digit planted collinear", P)[0], "planted triple missed (%d)" % trial)
        P[k] = (P[k][0] + 1, P[k][1])
        st.expect(orient(P[i], P[j], P[k]) == -(P[j][1] - P[i][1]), "near-miss orientation inexact")
        st.case("700-digit near miss", P)

    # Tiny clusters far apart: directions from far pivots agree to hundreds of
    # digits, so the floating hint is useless and the exact sort must decide.
    for trial in range(120):
        centres = [(rng.randint(-big, big), rng.randint(-big, big)) for _ in range(3)]
        P = []
        for c in centres:
            for _ in range(rng.randint(1, 3)):
                P.append((c[0] + rng.randint(-50, 50), c[1] + rng.randint(-50, 50)))
        if len(P) < 4:
            continue
        st.case("clusters", P, presorts=("float", "reverse", "shuffle"))
        c = centres[0]
        a, b = rng.randint(1, 9), rng.randint(-9, 9)
        Q = P + [(c[0] + a, c[1] + b), (c[0] + 2 * a, c[1] + 2 * b), (c[0] + 3 * a, c[1] + 3 * b)]
        st.expect(st.case("cluster planted collinear", Q)[0], "cluster triple missed (%d)" % trial)

    # Medium sets with a planted triple.
    for trial in range(4):
        P = [(rng.randint(-10 ** 300, 10 ** 300), rng.randint(-10 ** 300, 10 ** 300)) for _ in range(26)]
        st.case("medium", P)
        i, j, k = rng.sample(range(len(P)), 3)
        P[k] = (2 * P[i][0] - P[j][0], 2 * P[i][1] - P[j][1])
        st.expect(st.case("medium planted", P)[0], "medium planted triple missed (%d)" % trial)

    st.expect(st.general >= 500 and st.degenerate >= 500,
              "too few cases of one kind: general %d, degenerate %d" % (st.general, st.degenerate))
    print("selftest_seed=%d" % seed)
    print("selftest_cases general_position=%d degenerate=%d" % (st.general, st.degenerate))
    print("selftest_failures=%d" % st.failures)
    print("selftest=%s" % ("PASS" if st.failures == 0 else "FAIL"))
    return 0 if st.failures == 0 else 3


def main():
    ap = argparse.ArgumentParser(description="Exact crossing count and general-position "
                                             "certificate for straight-line drawings of K_n.")
    ap.add_argument("files", nargs="*")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--direct-per-pivot", type=int, default=2)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--no-hash", action="store_true", help="skip the gcd-based general-position check")
    args = ap.parse_args()
    if args.selftest:
        if args.files:
            ap.error("--selftest takes no files")
        return selftest(args.seed)
    if not 1 <= len(args.files) <= 2:
        ap.error("give one or two files")
    print("jobs=%d" % args.jobs)
    results = [report(f, args) for f in args.files]
    worst = max(r[0] for r in results)
    if len(results) == 2 and worst == 0:
        (_, n1, c1), (_, n2, c2) = results
        if n1 == n2:
            print("difference_first_minus_second=%d" % (c1 - c2))
        else:
            print("difference_first_minus_second=not comparable (n differs: %d vs %d)" % (n1, n2))
    print("overall=%s" % ("PASS" if worst == 0 else "FAIL"))
    return worst


if __name__ == "__main__":
    sys.exit(main())
