#!/usr/bin/env python3
"""Blind exact verifier for double random-current connectivity laws.

Part 1: star-triangle surgery.
  Ports p1, p2, p3 are joined either by a triangle or by a star with a
  hidden centre. The star has the same spin correlations as the triangle.
  Both gadgets are attached to the same exterior, which contains cycles.
  The script checks that:
    - the spin marginals agree;
    - for the double current with sources (F, empty), the signed difference
      P_triangle - P_star of the visible connectivity law equals
          delta * W_ext(F, empty; E) / (Zhat_F * Zhat_empty)
      summed over the exterior partitions E in which the three ports lie in
      three distinct blocks, times
          [E + all ports joined] - sum over pairs [E + pair joined] + 2 [E].
  Here delta is the local (empty, empty) excess probability that the
  triangle joins all three ports. Zhat_X is the full Z_X divided by the
  vacuum Z of the local gadget. W_ext is the unnormalized exterior
  double-current weight.
  Negative controls: a wrong normalization, and dropping the condition that
  the ports lie in distinct exterior blocks.

Part 2: two-port replacement.
  One bond of a triangle-free visible cycle is replaced by a hidden
  Wheatstone bridge with the same effective tanh. The visible laws must
  coincide.

Double-current model.
  Put t_e = tanh K_e. Summing K^n/n! over n of fixed parity gives cosh K
  (n even) or sinh K (n odd). After dividing by prod cosh^2:
    - a pair of parity patterns (w1, w2) with boundaries (A, B) has weight
      t^w1 * t^w2;
    - an edge odd in either current is open;
    - an edge even in both currents is open (n1 + n2 > 0) independently,
      with probability 1 - 1/cosh^2 K_e = t_e^2.
  The total mass is Z_A * Z_B, where Z_X sums t^w over edge sets w with
  boundary X. Hidden vertices relay connections between visible vertices.

Star tanhs are irrational. Each tanh is stored as r_e * sqrt(R)**k_e with
r_e and R rational and k_e in {0, 1}. Any parity pattern whose boundary
avoids the hidden centre uses an even number of star edges, so only rational
numbers should appear. The script checks this instead of assuming it.
"""

from fractions import Fraction as Fr
from math import gcd
import sys

PASSED = []
FAILED = []
RADICAL_LEAKS = [0]
MASS = [0, 0]  # [law evaluations, evaluations whose total mass != Z_A Z_B]

# canonical partitions of three ports (p1, p2, p3)
ALL, P12, P13, P23, NONE = (0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2)
LOCAL_VECTOR = {ALL: 1, P12: -1, P13: -1, P23: -1, NONE: 2}


def lcm(a, b):
    return a // gcd(a, b) * b


def fmt(x):
    if isinstance(x, (tuple, list)):
        return "(" + ", ".join(fmt(y) for y in x) + ")"
    return str(x)


# ---------------------------------------------------------------- partitions

def canon(labels):
    """Canonical block labels in order of first appearance."""
    seen = {}
    return tuple(seen.setdefault(x, len(seen)) for x in labels)


def join(part, i, j):
    """Merge the blocks containing visible vertices i and j."""
    a, b = part[i], part[j]
    return canon(a if x == b else x for x in part)


def show_partition(part, names):
    blocks = {}
    for v, b in enumerate(part):
        blocks.setdefault(b, []).append(names[v])
    return "|".join(" ".join(bl) for bl in blocks.values())


def show_set(mask, names):
    return "{" + ",".join(names[v] for v in range(len(names)) if mask >> v & 1) + "}"


def vset(*vs):
    mask = 0
    for v in vs:
        mask |= 1 << v
    return mask


def cycle_rank(n, pairs):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    comps = n
    for u, v in pairs:
        a, b = find(u), find(v)
        if a != b:
            parent[a] = b
            comps -= 1
    return len(pairs) - n + comps


def triangle_count(n, pairs):
    adj = set()
    for u, v in pairs:
        if u != v:
            adj.add((u, v))
            adj.add((v, u))
    return sum(1 for a in range(n) for b in range(a + 1, n) for c in range(b + 1, n)
               if (a, b) in adj and (b, c) in adj and (a, c) in adj)


# ------------------------------------------------------------------- network

class Network:
    """Graph on vertices 0..n-1, of which 0..nvis-1 are visible.

    edges: list of (u, v, r, k) with tanh = r * sqrt(R)**k, k in {0, 1}.
    """

    def __init__(self, n, nvis, edges, R=Fr(1)):
        self.n, self.nvis, self.edges, self.R = n, nvis, list(edges), Fr(R)
        m = len(self.edges)
        self.m = m
        N = 1 << m
        bd = [0] * N
        wr = [Fr(1)] * N
        wk = [0] * N
        for mask in range(1, N):
            low = mask & -mask
            i = low.bit_length() - 1
            prev = mask ^ low
            u, v, r, k = self.edges[i]
            bd[mask] = bd[prev] ^ (1 << u) ^ (1 << v)
            x = wr[prev] * r
            par = wk[prev]
            if k:
                if par:
                    x *= self.R  # sqrt(R) * sqrt(R) = R
                    par = 0
                else:
                    par = 1
            wr[mask] = x
            wk[mask] = par
        self.wr, self.wk = wr, wk
        # squared tanhs are rational in all cases
        self.q = [r * r * (self.R if k else 1) for (u, v, r, k) in self.edges]
        self.groups = {}
        for mask in range(N):
            self.groups.setdefault(bd[mask], []).append(mask)
        self.label = [self._partition(S) for S in range(N)]

    def _partition(self, S):
        parent = list(range(self.n))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for i, (u, v, _, _) in enumerate(self.edges):
            if S >> i & 1:
                a, b = find(u), find(v)
                if a != b:
                    parent[a] = b
        return canon(find(x) for x in range(self.nvis))

    def even_weight(self, w):
        if self.wk[w]:
            RADICAL_LEAKS[0] += 1
        return self.wr[w]

    def Z(self, X):
        """Sum of t^w over edge sets w with boundary X."""
        return sum((self.even_weight(w) for w in self.groups.get(X, ())), Fr(0))

    def law(self, A, B):
        """Unnormalized law of the visible connectivity partition of the
        double current with sources (A, B), together with Z_A and Z_B."""
        wa = [(w, self.even_weight(w)) for w in self.groups.get(A, ())]
        wb = [(w, self.even_weight(w)) for w in self.groups.get(B, ())]
        agg = {}
        for w1, x1 in wa:
            for w2, x2 in wb:
                U = w1 | w2  # edges odd in at least one current: forced open
                agg[U] = agg.get(U, 0) + x1 * x2
        N = 1 << self.m
        den = 1
        for x in agg.values():
            den = lcm(den, Fr(x).denominator)
        vals = [0] * N
        for U, x in agg.items():
            x = Fr(x)
            vals[U] = x.numerator * (den // x.denominator)
        # edges even in both currents: open with probability t^2, independently
        for i in range(self.m):
            bit = 1 << i
            a, b = self.q[i].numerator, self.q[i].denominator
            c = b - a
            for mask in range(N):
                if mask & bit:
                    continue
                x0 = vals[mask]
                x1 = vals[mask | bit]
                vals[mask | bit] = b * x1 + a * x0
                vals[mask] = c * x0
            den *= b
        out = {}
        for S in range(N):
            if vals[S]:
                key = self.label[S]
                out[key] = out.get(key, 0) + vals[S]
        law = {k: Fr(v, den) for k, v in out.items()}
        za, zb = self.Z(A), self.Z(B)
        MASS[0] += 1
        if sum(law.values(), Fr(0)) != za * zb:
            MASS[1] += 1
        return law, za, zb

    def prob_law(self, A, B):
        law, za, zb = self.law(A, B)
        n = za * zb
        return {k: v / n for k, v in law.items()}


# ----------------------------------------------------------------- reporting

def verdict(name, ok):
    (PASSED if ok else FAILED).append(name)
    print(("[PASS] " if ok else "[FAIL] ") + name)


def check_value(name, expected, actual, ok=None):
    if ok is None:
        ok = expected == actual
    verdict(name, ok)
    print("       expected: " + fmt(expected))
    print("       actual:   " + fmt(actual))


def check_maps(name, expected, actual, key_fmt, universe=(), want_equal=True,
               exp_label="expected"):
    keys = sorted(set(expected) | set(actual) | set(universe))
    mism = [k for k in keys if expected.get(k, 0) != actual.get(k, 0)]
    nz_e = sum(1 for k in keys if expected.get(k, 0) != 0)
    nz_a = sum(1 for k in keys if actual.get(k, 0) != 0)
    ok = (not mism) if want_equal else bool(mism)
    verdict(name, ok)
    extra = "" if want_equal else "  [control passes only if the wrong model disagrees]"
    print("       entries: %d; nonzero %s: %d; nonzero actual: %d; mismatching entries: %d%s"
          % (len(keys), exp_label, nz_e, nz_a, len(mism), extra))
    shown = mism[:3] or [k for k in keys if actual.get(k, 0) != 0][:3] or keys[:1]
    for k in shown:
        print("       %s: %s %s, actual %s"
              % (key_fmt(k), exp_label, expected.get(k, 0), actual.get(k, 0)))


def signed_difference(law_a, law_b):
    d = {}
    for k in set(law_a) | set(law_b):
        x = law_a.get(k, 0) - law_b.get(k, 0)
        if x != 0:
            d[k] = x
    return d


def surgery_prediction(ext_law, ports, delta, norm, require_distinct=True):
    """delta / norm * sum_E W_ext(E) * ([E+123] - [E+12] - [E+13] - [E+23] + 2[E]),
    restricted to exterior partitions E with three distinct port blocks."""
    i, j, k = ports
    pred = {}
    for E, w in ext_law.items():
        if require_distinct and len({E[i], E[j], E[k]}) < 3:
            continue
        c = delta * w / norm
        for P, s in ((join(join(E, i, j), i, k), 1), (join(E, i, j), -1),
                     (join(E, i, k), -1), (join(E, j, k), -1), (E, 2)):
            pred[P] = pred.get(P, 0) + s * c
    return {P: x for P, x in pred.items() if x != 0}


# ------------------------------------------------------------- star-triangle

SYMMETRIC_HAND = {
    "star_sq": (Fr(2, 3), Fr(2, 3), Fr(2, 3)),
    "corr": (Fr(2, 3), Fr(2, 3), Fr(2, 3)),
    "tri_local": {ALL: Fr(1, 3), P12: Fr(1, 9), P13: Fr(1, 9), P23: Fr(1, 9), NONE: Fr(1, 3)},
    "star_local": {ALL: Fr(8, 27), P12: Fr(4, 27), P13: Fr(4, 27), P23: Fr(4, 27),
                   NONE: Fr(7, 27)},
    "delta": Fr(1, 27),
}


def star_triangle_case(title, t12, t13, t23, hand=None):
    print()
    print("=== star-triangle surgery: %s ===" % title)
    P1, P2, P3, XV, YV = range(5)
    names = ["p1", "p2", "p3", "x", "y"]
    ports = (P1, P2, P3)
    pairs = ((P1, P2), (P1, P3), (P2, P3))

    # correlations of the free triangle; star tanhs s_i = sqrt(R)/c_jk give s_i s_j = c_ij
    tau = t12 * t13 * t23
    c12 = (t12 + t13 * t23) / (1 + tau)
    c13 = (t13 + t12 * t23) / (1 + tau)
    c23 = (t23 + t12 * t13) / (1 + tau)
    R = c12 * c13 * c23
    r1, r2, r3 = 1 / c23, 1 / c13, 1 / c12

    tri_edges = [(P1, P2, t12, 0), (P1, P3, t13, 0), (P2, P3, t23, 0)]

    def star_edges(centre):
        return [(centre, P1, r1, 1), (centre, P2, r2, 1), (centre, P3, r3, 1)]

    tri = Network(3, 3, tri_edges)
    star = Network(4, 3, star_edges(3), R)

    exp_sq = hand["star_sq"] if hand else (c12 * c13 / c23, c12 * c23 / c13, c13 * c23 / c12)
    got_sq = tuple(star.q)
    check_value("%s: star tanh^2 (s1^2, s2^2, s3^2), each in (0, 1)" % title, exp_sq, got_sq,
                ok=(tuple(exp_sq) == got_sq and all(0 < s < 1 for s in got_sq)))

    exp_corr = hand["corr"] if hand else (c12, c13, c23)
    for net, nm in ((tri, "triangle"), (star, "star")):
        z0 = net.Z(0)
        got = tuple(net.Z(vset(i, j)) / z0 for i, j in pairs)
        check_value("%s: local pair correlations Z_ij/Z_0 of the %s (p1p2, p1p3, p2p3)"
                    % (title, nm), exp_corr, got)

    # closed-form local laws for sources (empty, empty)
    q12, q13, q23 = t12 * t12, t13 * t13, t23 * t23
    nrm = (1 + tau) ** 2
    tri_closed = {
        NONE: (1 - q12) * (1 - q13) * (1 - q23) / nrm,
        P12: q12 * (1 - q13) * (1 - q23) / nrm,
        P13: q13 * (1 - q12) * (1 - q23) / nrm,
        P23: q23 * (1 - q12) * (1 - q13) / nrm,
    }
    tri_closed[ALL] = 1 - sum(tri_closed.values())
    s1, s2, s3 = exp_sq
    star_closed = {
        ALL: s1 * s2 * s3,
        P12: s1 * s2 * (1 - s3),
        P13: s1 * s3 * (1 - s2),
        P23: s2 * s3 * (1 - s1),
    }
    star_closed[NONE] = 1 - sum(star_closed.values())
    exp_tri = hand["tri_local"] if hand else tri_closed
    exp_star = hand["star_local"] if hand else star_closed

    def lfmt(k):
        return show_partition(k, names[:3])

    tri_loc = tri.prob_law(0, 0)
    star_loc = star.prob_law(0, 0)
    check_maps("%s: local triangle connectivity law, sources (empty, empty)" % title,
               exp_tri, tri_loc, lfmt)
    check_maps("%s: local star connectivity law, sources (empty, empty)" % title,
               exp_star, star_loc, lfmt)

    delta = tri_loc.get(ALL, Fr(0)) - star_loc.get(ALL, Fr(0))
    exp_delta = hand["delta"] if hand else tri_closed[ALL] - star_closed[ALL]
    check_value("%s: local delta = P_tri(all ports joined) - P_star(all ports joined), must be > 0"
                % title, exp_delta, delta, ok=(delta == exp_delta and delta > 0))
    check_maps("%s: local signed law tri - star = delta*([all] - [p1p2] - [p1p3] - [p2p3] + 2[none])"
               % title, {k: delta * s for k, s in LOCAL_VECTOR.items()},
               signed_difference(tri_loc, star_loc), lfmt, universe=LOCAL_VECTOR)
    for loc, nm in ((tri_loc, "triangle"), (star_loc, "star")):
        got = tuple(sum((p for k, p in loc.items() if k[i] == k[j]), Fr(0)) for i, j in pairs)
        check_value("%s: local P(p_i <-> p_j) of the %s equals <s_i s_j>^2" % (title, nm),
                    tuple(c * c for c in exp_corr), got)

    # common exterior with cycles; p2-p3 is also joined directly in the exterior
    ext_edges = [(P1, XV, Fr(1, 3), 0), (XV, YV, Fr(2, 5), 0), (YV, P1, Fr(1, 2), 0),
                 (XV, P2, Fr(3, 7), 0), (YV, P3, Fr(1, 4), 0), (P2, P3, Fr(3, 5), 0)]
    rank = cycle_rank(5, [(u, v) for u, v, _, _ in ext_edges])
    check_value("%s: exterior cycle rank" % title, ">= 1", rank, ok=rank >= 1)
    ext = Network(5, 5, ext_edges)
    GT = Network(5, 5, ext_edges + tri_edges)
    GS = Network(6, 5, ext_edges + star_edges(5), R)

    zt0, zs0 = tri.Z(0), star.Z(0)
    subsets = range(1 << 5)
    zhat_T = {X: GT.Z(X) / zt0 for X in subsets}
    zhat_S = {X: GS.Z(X) / zs0 for X in subsets}
    check_maps("%s: Zhat_X = Z_X(full)/Z_0(local gadget), triangle (expected) vs star (actual), all X"
               % title, zhat_T, zhat_S, lambda X: "Zhat" + show_set(X, names))
    gt0, gs0 = GT.Z(0), GS.Z(0)
    check_maps("%s: spin marginals <sigma_X>, triangle (expected) vs star (actual), all visible X"
               % title, {X: GT.Z(X) / gt0 for X in subsets}, {X: GS.Z(X) / gs0 for X in subsets},
               lambda X: "<sigma" + show_set(X, names) + ">")

    def pfmt(k):
        return show_partition(k, names)

    sources = [(), (XV, YV), (P1, YV), (P1, P2, XV, YV), (P1, P2), (P1, P2, P3, XV)]
    for src in sources:
        F = vset(*src)
        tag = "%s: sources (F, empty), F=%s" % (title, show_set(F, names))
        lawT = GT.prob_law(F, 0)
        lawS = GS.prob_law(F, 0)
        support = set(lawT) | set(lawS)
        actual = signed_difference(lawT, lawS)
        ext_law, _, _ = ext.law(F, 0)
        norm = zhat_T[F] * zhat_T[0]
        pred = surgery_prediction(ext_law, ports, delta, norm)
        check_maps("%s: signed law P_tri - P_star equals the surgery formula" % tag,
                   pred, actual, pfmt, universe=support)
        w_distinct = sum((w for E, w in ext_law.items()
                          if len({E[P1], E[P2], E[P3]}) == 3), Fr(0))
        check_value("%s: signed law nonzero iff exterior weight with distinct port blocks > 0" % tag,
                    "%s (distinct-port exterior weight %s)"
                    % ("nonzero" if w_distinct > 0 else "zero", w_distinct),
                    "%s (%d partitions changed)" % ("nonzero" if actual else "zero", len(actual)),
                    ok=((w_distinct > 0) == bool(actual)))
        if src in ((), (XV, YV)):
            raw = GT.Z(F) * GT.Z(0)
            check_maps("%s: NEGATIVE CONTROL normalization by raw triangle-network Z_F Z_0 "
                       "(local vacuum Z not removed) is rejected" % tag,
                       surgery_prediction(ext_law, ports, delta, raw), actual, pfmt,
                       universe=support, want_equal=False, exp_label="wrong-model")
            extn = ext.Z(F) * ext.Z(0)
            check_maps("%s: NEGATIVE CONTROL normalization by exterior-only Z_F Z_0 is rejected" % tag,
                       surgery_prediction(ext_law, ports, delta, extn), actual, pfmt,
                       universe=support, want_equal=False, exp_label="wrong-model")
        if src in ((), (P1, P2)):
            check_maps("%s: NEGATIVE CONTROL ignoring exterior port connectivity "
                       "(vector applied for every exterior partition) is rejected" % tag,
                       surgery_prediction(ext_law, ports, delta, norm, require_distinct=False),
                       actual, pfmt, universe=support, want_equal=False, exp_label="wrong-model")


# ------------------------------------------------------------------ two-port

def two_port_case():
    print()
    print("=== two-port replacement of one bond of a triangle-free visible cycle ===")
    A, B, C, D, E = range(5)
    names = ["a", "b", "c", "d", "e"]
    t1, t2, t3, t4, t5 = Fr(1, 2), Fr(2, 3), Fr(1, 3), Fr(3, 4), Fr(1, 5)
    # Wheatstone bridge between a (0) and b (1) with hidden h1 (2), h2 (3)
    bridge = [(0, 2, t1, 0), (2, 1, t2, 0), (0, 3, t3, 0), (3, 1, t4, 0), (2, 3, t5, 0)]
    comp = Network(4, 2, bridge)
    check_value("two-port: cycle rank of the hidden bridge (2 hidden vertices)", 2,
                cycle_rank(4, [(u, v) for u, v, _, _ in bridge]))

    z0 = 1 + t1 * t3 * t5 + t2 * t4 * t5 + t1 * t2 * t3 * t4
    zab = t1 * t2 + t3 * t4 + t1 * t5 * t4 + t3 * t5 * t2
    t_eff = comp.Z(vset(0, 1)) / comp.Z(0)
    check_value("two-port: effective tanh Z_ab/Z_0 of the bridge (closed form vs enumeration)",
                zab / z0, t_eff)
    loc = comp.prob_law(0, 0)
    check_value("two-port: inside the bridge, P^(empty,empty)(a <-> b) equals t_eff^2",
                t_eff * t_eff, loc.get((0, 0), Fr(0)))

    cycle = [(B, C, Fr(2, 5), 0), (C, D, Fr(1, 3), 0), (D, A, Fr(3, 7), 0), (D, E, Fr(1, 2), 0)]
    vis_pairs = [(A, B)] + [(u, v) for u, v, _, _ in cycle]
    check_value("two-port: visible graph (triangle count, cycle rank)", (0, 1),
                (triangle_count(5, vis_pairs), cycle_rank(5, vis_pairs)))
    bond = Network(5, 5, cycle + [(A, B, t_eff, 0)])
    hidden = Network(7, 5, cycle + [(A, 5, t1, 0), (5, B, t2, 0), (A, 6, t3, 0),
                                    (6, B, t4, 0), (5, 6, t5, 0)])
    zc0 = comp.Z(0)
    subsets = range(1 << 5)
    check_maps("two-port: Z_X with bond (expected) vs Z_X with bridge / bridge vacuum Z (actual), all X",
               {X: bond.Z(X) for X in subsets}, {X: hidden.Z(X) / zc0 for X in subsets},
               lambda X: "Z" + show_set(X, names))

    def pfmt(k):
        return show_partition(k, names)

    for sa, sb in [((), ()), ((A, C), ()), ((A, B), ()), ((B, E), ()),
                   ((A, B), (C, E)), ((B, D), (A, C))]:
        Am, Bm = vset(*sa), vset(*sb)
        check_maps("two-port: sources (%s, %s): law with bond (expected) vs law with bridge (actual)"
                   % (show_set(Am, names), show_set(Bm, names)),
                   bond.prob_law(Am, Bm), hidden.prob_law(Am, Bm), pfmt)
    t_wrong = (t1 * t2 + t3 * t4) / (1 + t1 * t2 * t3 * t4)
    wrong = Network(5, 5, cycle + [(A, B, t_wrong, 0)])
    check_maps("two-port: NEGATIVE CONTROL bond tanh of the bridge without its cross edge is rejected",
               wrong.prob_law(0, 0), hidden.prob_law(0, 0), pfmt,
               want_equal=False, exp_label="wrong-model")


# ---------------------------------------------------------------------- main

def main():
    star_triangle_case("symmetric, triangle tanh 1/2, star tanh sqrt(2/3)",
                       Fr(1, 2), Fr(1, 2), Fr(1, 2), hand=SYMMETRIC_HAND)
    star_triangle_case("unequal triangle tanhs (1/2, 1/3, 1/4)", Fr(1, 2), Fr(1, 3), Fr(1, 4))
    two_port_case()
    print()
    print("=== global consistency ===")
    check_value("weights with an odd power of sqrt(R) encountered", 0, RADICAL_LEAKS[0])
    check_value("law evaluations whose total mass differs from Z_A Z_B (of %d)" % MASS[0],
                0, MASS[1])
    print()
    print("SUMMARY: %d checks passed, %d failed" % (len(PASSED), len(FAILED)))
    for name in FAILED:
        print("  FAILED: " + name)
    sys.exit(1 if FAILED else 0)


if __name__ == "__main__":
    main()
