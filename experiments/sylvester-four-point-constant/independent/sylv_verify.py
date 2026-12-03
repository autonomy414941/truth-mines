#!/usr/bin/env python3
"""Exact verifier: limiting convex-position probability of a weighted flat-arc measure.

Usage: python3 -I sylv_verify.py POINTS WEIGHTS [--certificate PATH]

Model.  Centre i (integer coordinates, general position) carries integer mass
w_i >= 0.  Every positive-mass centre is replaced by a short, strictly convex
parabolic arc  a_i + eps*(t*d_i + delta*t^2*n_i),  t uniform in [-1, 1], where
the line through a_i with direction d_i avoids every other positive-mass centre
and n_i is one of the two normals (the bend).  Four i.i.d. samples are drawn
from the mixture with weights w_i / W.  As eps, delta -> 0 the probability that
the four samples are in convex position converges to an exact rational; this
program computes its minimum over the finitely many combinatorial choices of
(d_i, bend_i).

Limit rules per multiset of labels (derived in the report printed below):
  four distinct labels : convex iff the four centres are in convex position
  {a,a,b,c}            : convex iff b and c lie on the same side of line L_a
  {a,a,b,b}            : always convex
  {a,a,a,b}            : convex iff b lies on the side the arc at a opens to
  {a,a,a,a}            : always convex
Every term depends on the choice at a single centre, so the minimisation splits
into one independent problem per centre.

Every predicate uses exact integer arithmetic; no floating point is used.
"""
import sys
import time
from fractions import Fraction

HISTORICAL_UNIFORM_CROSSINGS = 771218714414
REF_FRACTION = Fraction(43317371729896, 113858494707069)
REF_DECIMAL = Fraction(380445, 10**6)


class InputError(Exception):
    """The input files are malformed or violate general position."""


class VerificationError(Exception):
    """An internal consistency check failed."""


def parse_points(text):
    tokens = text.split()
    if not tokens:
        raise InputError("points: empty input")
    n = int(tokens[0])
    if n < 0 or len(tokens) != 1 + 2 * n:
        raise InputError(f"points: header says {n} points but {len(tokens) - 1} coordinates follow")
    vals = [int(t) for t in tokens[1:]]
    return [(vals[2 * i], vals[2 * i + 1]) for i in range(n)]


def parse_weights(text, n):
    vals = [int(t) for t in text.split()]
    if len(vals) != n:
        raise InputError(f"weights: expected {n} values, found {len(vals)}")
    if any(v < 0 for v in vals):
        raise InputError("weights: negative mass")
    return vals


class Analysis:
    """Exact integer results for one set of positive-mass centres."""

    def __init__(self, **kw):
        self.__dict__.update(kw)

    @property
    def probability(self):
        return Fraction(self.numerator, self.W ** 4)


def analyze(pts, ws, certify=False):
    """Exact limiting statistics for centres `pts` with positive integer masses `ws`.

    Raises InputError on duplicate points or three collinear points.
    With certify=True every optimal line is rebuilt as an explicit integer
    direction vector and re-evaluated by direct side tests.
    """
    m = len(pts)
    if m != len(ws) or m == 0:
        raise InputError("need at least one centre and one mass per centre")
    if any(w <= 0 for w in ws):
        raise InputError("analyze() expects positive masses only")

    W = sum(ws)
    e1 = e2 = e3 = e4 = 0
    for w in ws:
        e4 += w * e3
        e3 += w * e2
        e2 += w * e1
        e1 += w
    Q = sum(w * w for w in ws)
    P4 = sum(w ** 4 for w in ws)

    # Exact sort key for directions: for u = (x, y) with y > 0 the angle grows
    # with -x/y.  Distinct ratios with |y| < 2^B differ by more than 2^(-2B),
    # so floor(-x * 2^K / y) with K = 2B + 2 separates them.  The order is
    # re-certified below by exact cross products of consecutive entries.
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    B = max(max(xs) - min(xs), max(ys) - min(ys), 1).bit_length()
    K = 2 * B + 2
    LOW = -(1 << (K + B + 2))  # key of the direction with angle 0

    nc2 = 0        # 2 * sum_p w_p * (mass of triangles of other centres containing p)
    pair4 = 0      # 4 * sum over unordered pairs {p,q} of w_p w_q (e2(left) + e2(right))
    num_211 = 0    # ordered-tuple numerator of the 2+1+1 pattern at the optimum
    num_31 = 0     # ordered-tuple numerator of the 3+1 pattern at the optimum
    tot_211 = 0    # total ordered-tuple mass of the 2+1+1 pattern
    tot_31 = 0     # total ordered-tuple mass of the 3+1 pattern
    witnesses = []

    for i in range(m):
        px, py = pts[i]
        wi = ws[i]
        items = []
        append = items.append
        for j in range(m):
            if j == i:
                continue
            qx, qy = pts[j]
            dx = qx - px
            dy = qy - py
            if dy > 0 or (dy == 0 and dx > 0):
                up = 1
            elif dx == 0 and dy == 0:
                raise InputError(f"duplicate point: entries {i} and {j}")
            else:
                up = 0
                dx = -dx
                dy = -dy
            append((LOW if dy == 0 else ((-dx) << K) // dy, j, up, dx, dy))
        items.sort()
        k = len(items)
        for t in range(k - 1):
            _, ja, _, ax, ay = items[t]
            _, jb, _, bx, by = items[t + 1]
            if ax * by - ay * bx <= 0:
                raise InputError(f"centres {i}, {ja}, {jb} are collinear (or the angular order failed)")

        wl = [ws[it[1]] for it in items]
        ul = [it[2] for it in items]
        t1 = [0, 0]
        t2 = [0, 0]
        for w, u in zip(wl, ul):
            t1[u] += w
            t2[u] += w * w
        R1 = W - wi          # mass of the other centres
        R2 = Q - wi * wi     # sum of squared masses of the other centres
        e2o = e2 - wi * R1
        e3o = e3 - wi * e2o

        # Around centre i, list the other centres by angle in [0, 2pi): the
        # up-flagged ones in sorted order, then the others.  For centre b the
        # open half-plane left of the ray i->b holds the same-flag centres
        # after b and the other-flag centres before b.
        p1 = [0, 0]
        p2 = [0, 0]
        outside2 = 0
        pairs2 = 0
        for w, u in zip(wl, ul):
            v = 1 - u
            s1 = t1[u] - p1[u] - w + p1[v]
            s2 = t2[u] - p2[u] - w * w + p2[v]
            r1 = R1 - w - s1
            r2 = R2 - w * w - s2
            eh2 = s1 * s1 - s2     # 2 * e2(left half-plane)
            er2 = r1 * r1 - r2     # 2 * e2(right half-plane)
            outside2 += w * eh2
            pairs2 += w * (eh2 + er2)
            p1[u] += w
            p2[u] += w * w
        # Triangles of other centres that miss centre i have exactly one vertex
        # seeing the other two inside its counter-clockwise open half-plane.
        nc2 += wi * (2 * e3o - outside2)
        pair4 += wi * pairs2

        # Rotate a line about centre i.  Before the first sorted direction the
        # left side holds exactly the up-flagged centres; crossing the
        # direction of centre b moves b to the other side.
        best = (0, -1, 0, 0)
        if k:
            mL = t1[1]
            best = None
            c2 = 6 * wi * wi
            c3 = 4 * wi ** 3
            for t in range(k):
                if ul[t]:
                    mL -= wl[t]
                else:
                    mL += wl[t]
                mR = R1 - mL
                lo = mL if mL < mR else mR
                same2 = mL * mL + mR * mR - R2      # 2 * same-side pair mass
                f = c2 * same2 + c3 * lo
                if best is None or f < best[0]:
                    best = (f, t, same2, lo)
        f, t, same2, lo = best
        num_211 += 6 * wi * wi * same2
        num_31 += 4 * wi ** 3 * lo
        tot_211 += 12 * wi * wi * e2o
        tot_31 += 4 * wi ** 3 * R1

        if certify:
            if k == 0:
                d = (1, 0)
            elif k == 1:
                d = (-items[0][4], items[0][3])
            elif t < k - 1:
                d = (items[t][3] + items[t + 1][3], items[t][4] + items[t + 1][4])
            else:
                d = (items[k - 1][3] - items[0][3], items[k - 1][4] - items[0][4])
            pl1 = pl2 = mi1 = mi2 = 0
            for j in range(m):
                if j == i:
                    continue
                c = d[0] * (pts[j][1] - py) - d[1] * (pts[j][0] - px)
                w = ws[j]
                if c > 0:
                    pl1 += w
                    pl2 += w * w
                elif c < 0:
                    mi1 += w
                    mi2 += w * w
                else:
                    raise VerificationError(f"witness line at centre {i} hits centre {j}")
            bend = 1 if pl1 <= mi1 else -1     # open towards the lighter side
            fb = 6 * wi * wi * (pl1 * pl1 - pl2 + mi1 * mi1 - mi2) + 4 * wi ** 3 * min(pl1, mi1)
            if fb != f:
                raise VerificationError(f"witness at centre {i} evaluates to {fb}, sweep gave {f}")
            witnesses.append((d, bend))

    if nc2 % 2 or pair4 % 4:
        raise VerificationError("parity check failed")
    nc = nc2 // 2
    c4 = e4 - nc
    c4_pairs = pair4 // 4 - 3 * e4
    if c4 != c4_pairs:
        raise VerificationError(f"convex 4-set mass disagrees: triangles {c4}, pair identity {c4_pairs}")

    num_1111 = 24 * c4
    num_22 = 3 * (Q * Q - P4)
    num_4 = P4
    if 24 * e4 + tot_211 + num_22 + tot_31 + num_4 != W ** 4:
        raise VerificationError("ordered-tuple pattern masses do not add up to W^4")
    numerator = num_1111 + num_211 + num_22 + num_31 + num_4
    return Analysis(
        m=m, W=W, e4=e4, c4=c4, numerator=numerator,
        num_1111=num_1111, num_211=num_211, num_22=num_22, num_31=num_31, num_4=num_4,
        tot_1111=24 * e4, tot_211=tot_211, tot_22=num_22, tot_31=tot_31, tot_4=num_4,
        witnesses=witnesses,
    )


def weighted_limit(pts, ws, certify=True):
    """Drop zero-mass centres, analyse the rest; returns (support indices, Analysis)."""
    support = [i for i, w in enumerate(ws) if w > 0]
    res = analyze([pts[i] for i in support], [ws[i] for i in support], certify=certify)
    return support, res


def dec(fr, digits=15):
    """Exact decimal truncation of a Fraction (no floating point)."""
    neg = fr < 0
    fr = -fr if neg else fr
    q = fr.numerator * 10 ** digits // fr.denominator
    s = str(q).rjust(digits + 1, "0")
    return ("-" if neg else "") + s[:-digits] + "." + s[-digits:]


def ratio(a, b):
    return f"{a}/{b}" if b else "n/a"


CONSTRUCTION_AUDIT = """\
Construction audit (asymptotically flat arcs: eps -> 0 and delta -> 0)
  x, y on arc a have chord direction d_a + delta*(s+t)*n_a -> d_a, and the
  common factor (t-s) cancels from every orientation sign, so each case below
  has conditional probability exactly 0 or 1 in the limit, independent of the
  parametrisation.
  distinct labels : centres are in general position, so the signs are stable.
  {a,a,b,c}       : b and c cannot lie in the thin triangles, so the set is
                    non-convex iff x-y (direction ~ +-d_a) points into the angle
                    b-a-c, that is iff L_a separates b from c.
  {a,a,b,b}       : the cone at one pair seen from the other pair has angle
                    O(eps), while d_a and d_b stay at a fixed angle to ab.
                    The set is always convex.
  {a,a,a,b}       : xyz is a proper triangle with the middle point below the
                    chord.  If b is on the opening side it sees only the chord
                    (convex).  Otherwise it sees both short edges and the middle
                    point falls inside triangle(x, z, b) (non-convex).
  {a,a,a,a}       : four points of a strictly convex curve are in convex position.
  Upper-bound logic: q* <= P(mu_eps) for every eps (the expected number of
  convex 4-sets among N i.i.d. points is C(N,4)*P, and the samples are a.s. in
  general position).  Hence q* <= lim P(mu_eps) = LIMIT PROBABILITY above.
  Scope: lines through another positive-mass centre and non-flat arcs fall
  outside this construction and are not considered."""


def main(argv):
    args = list(argv[1:])
    cert_path = None
    if "--certificate" in args:
        k = args.index("--certificate")
        cert_path = args[k + 1]
        del args[k:k + 2]
    if len(args) != 2:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    with open(args[0]) as fh:
        pts = parse_points(fh.read())
    with open(args[1]) as fh:
        ws = parse_weights(fh.read(), len(pts))
    return report(pts, ws, cert_path)


def report(pts, ws, cert_path=None):
    n = len(pts)
    ok = True
    print("== Exact flat-arc verifier ==")
    print(f"centres n = {n}; positive-mass centres = {sum(1 for w in ws if w > 0)}; "
          f"zero-mass centres = {sum(1 for w in ws if w == 0)}; total mass W = {sum(ws)}")

    t0 = time.time()
    uni = analyze(pts, [1] * n)
    print(f"[uniform] general position over all {n} centres: PASS "
          f"(certified angular orders, no collinear triple)  ({time.time() - t0:.1f}s)")
    print(f"[uniform] convex 4-sets (rectilinear crossings) = {uni.c4}  "
          f"[triangle and pair identities agree]")
    if n == 2643:
        good = uni.c4 == HISTORICAL_UNIFORM_CROSSINGS
        ok &= good
        print(f"[uniform] historical value {HISTORICAL_UNIFORM_CROSSINGS}: {'MATCH' if good else 'MISMATCH'}")
    pu = uni.probability
    print(f"[uniform] flat-arc limit with unit masses (informational) = {pu.numerator}/{pu.denominator}"
          f" = {dec(pu)}...")

    t0 = time.time()
    support, res = weighted_limit(pts, ws, certify=True)
    P = res.probability
    print(f"[weighted] analysed {res.m} positive-mass centres; every optimal line rebuilt as an "
          f"integer direction and re-checked by direct side tests: PASS  ({time.time() - t0:.1f}s)")
    print(f"[weighted] W = {res.W}; W^4 = {res.W ** 4}")
    print(f"[weighted] e4 (mass of 4-sets of distinct centres) = {res.e4}")
    print(f"[weighted] convex part of e4 = {res.c4}")
    print("[weighted] pattern numerators over W^4 (convex / all ordered tuples of that pattern):")
    for name, a, b in (("4 distinct", res.num_1111, res.tot_1111),
                       ("2+1+1     ", res.num_211, res.tot_211),
                       ("2+2       ", res.num_22, res.tot_22),
                       ("3+1       ", res.num_31, res.tot_31),
                       ("4         ", res.num_4, res.tot_4)):
        cp = dec(Fraction(a, b)) if b else "n/a"
        print(f"    {name}: {a} / {b}   conditional = {cp}...")
    print(f"[weighted] numerator N = {res.numerator}")
    print(f"LIMIT PROBABILITY (reduced) = {P.numerator}/{P.denominator}")
    print(f"                            = {dec(P, 18)}... (exact truncation)")

    print("\n== Comparison with the references ==")
    A, Bd = REF_FRACTION, REF_DECIMAL
    print(f"A = {A.numerator}/{A.denominator} = {dec(A, 18)}...")
    print(f"B = 0.380445 (stated by arXiv:2404.13155v2, citing the project paper)")
    print(f"A - B = {ratio((A - Bd).numerator, (A - Bd).denominator)} = {dec(A - Bd, 12)}...  "
          f"(A rounded to 6 places is {dec(A + Fraction(5, 10**7), 6)}; B is not a rounding of A)")
    for label, ref in (("A", A), ("B", Bd)):
        diff = P - ref
        rel = "<" if diff < 0 else (">" if diff > 0 else "=")
        print(f"P {rel} {label}:  P - {label} = {diff.numerator}/{diff.denominator} = {dec(diff, 15)}...")
    print("P == A exactly" if P == A else "P != A")

    print()
    print(CONSTRUCTION_AUDIT)

    if cert_path:
        with open(cert_path, "w") as fh:
            fh.write("# input_index direction_x direction_y bend(+1: opens to the left of d)\n")
            for idx, (d, bend) in zip(support, res.witnesses):
                fh.write(f"{idx} {d[0]} {d[1]} {bend}\n")
        print(f"\ncertificate written to {cert_path}")

    print()
    if not ok:
        print("VERDICT: VERIFICATION FAILED (historical uniform crossing count not reproduced)")
        return 1
    if P < A and P < Bd:
        print("VERDICT: P beats both references. This is a candidate new upper bound q* <= P; "
              "it needs independent review before any record claim.")
    elif P < A:
        print("VERDICT: P is below A but not below 0.380445, so no record claim.")
    elif P == A:
        print("VERDICT: P reproduces A exactly. It is not below 0.380445, so no record claim.")
    else:
        print("VERDICT: P beats neither reference, so no record claim.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except (InputError, VerificationError) as exc:
        print(f"VERDICT: VERIFICATION FAILED: {type(exc).__name__}: {exc}")
        sys.exit(1)
