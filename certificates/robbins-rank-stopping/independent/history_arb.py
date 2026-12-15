#!/usr/bin/env python3
"""
Rigorous Arb (python-flint) upper bound for a one-veto Robbins policy in the
planar Poisson model.

Model
-----
Unit-intensity Poisson process on (s, X) in (0,1] x (0,inf).  s = time to go,
so arrivals come in decreasing s.  X = value.  The rank of a point is
1 + the number of points of the whole process with a smaller value.

Policy
------
Candidate: the first arrival with s*X <= b, where b = 11/5.  At the candidate
put r = its s, x = its X, y = r*x in (0, b].  It observes
    k = #earlier points with z := r*X < y,
    l = #earlier points with y < z < 4.
It stops if S <= C and vetoes otherwise.  S and C are the conditional mean
ranks, given (r, y, k, l), of stopping now and of vetoing.  After a veto the
fallback stops at the first later arrival with s*X <= 2.

Poisson densities
-----------------
P(no candidate with s in (r,1]) = exp(-int_r^1 b/s ds) = r^b.  The candidate
therefore has density r^b dr dx = r^(b-1) dr dy on (0,1) x (0,b].

Given the candidate:
  * earlier points form a unit Poisson process on E = {s in (r,1], s*X > b};
  * later points form an unrestricted unit Poisson process on s < r.
Put F(c) = |E cap {X < c/r}|:
    F(c) = 0                                (c <= b r)
         = b (w - 1 - ln w),  w = c/(b r)   (b r < c <= b)
         = c (1-r)/r + b ln r               (c >= b)
    F'(c) = 1/r - b/c on (b r, b),   (1-r)/r on (b, inf).
Then k ~ Poi(Ak) and l ~ Poi(Al) are independent, with Ak = F(y) and
Al = F(4) - F(y).  Given the counts, the points are i.i.d. uniform on their
regions.

Stop value
----------
S = 1 + k + y.  Later points below x are Poi(r x) = Poi(y).

Veto value
----------
From r on, the fallback selects (s', x') with density
(s'/r)^2 ds' dx' = (s'/r)^2 / s' ds' dy' (y' = s' x' <= 2).
With sigma = s'/r this is sigma dsigma dy' on (0,1) x (0,2).
Let c' = r x' = y'/sigma be the selected value on the z-scale.  Then
    P(c' > c) = G(c) = 1 - c/3 (c <= 2),   4/(3 c^2) (c >= 2),
    Phi = 1 - G,   density 1/3 on (0,2) and 8/(3 c^3) on (2, inf).

Rank of the selection = 1 + later points below x' + current point
+ earlier points below x'.
  later, s < s'      : mean y',                          E y' = 1;
  later, s' < s < r  : region {2/s < X < x'}, mean 2 (v - 1 - ln v) 1{v > 1}
                       with v = c'/2;  E = (4/3) int_1^inf (u-1-ln u) u^-3 du
                       = 1/3;
  current point      : P(c' > y) = G(y);
  earlier, given k,l : k alpha + l beta + (1-r)/r E(c'-4)_+,
                       where (1-r)/r E(c'-4)_+ = (1-r)/(3r).
    1 - alpha = int_{br}^{y} F' Phi dc / F(y)      (F'-weighted mean of Phi)
    beta      = int_{y v br}^{4} F' G dc / Al      (F'-weighted mean of G)
Hence C = 2 + G(y) + k alpha + l beta + 1/(3r) and
    D := S - C = k (1 - alpha) - l beta + psi(y) - 1 - 1/(3r),
    psi(y) = y - G(y).

The policy value is V = E min(S, C) = E S - E D_+, with
    E S = 1 + b/2 + E Ak = 1 + b/2 + 1/(b^2 - 1)
because E Ak = b^2/(b+1) int_0^1 t^(b-1) (1/t - 1 + ln t) dt = 1/(b^2-1).
For b = 11/5 this is E S = 1133/480.

The verifier certifies V <= E S - (a rigorous lower bound on E D_+).

Extremal bounds on a cell [r0,r1] x [y0,y1] (nodes are exact rationals)
-----------------------------------------------------------------------
 (i)   Ak = b (w-1-ln w) 1{w>1} for w=y/(br) increases in y and decreases in r.
       So Ak >= Ak(r1, y0).
 (ii)  d_r Al = (max(y, br) - 4)/r^2 < 0 and d_y Al = -F'(y) <= 0.
       So Al <= Al(r0, y0).
 (iii) 1 - alpha is the F'-weighted mean of the increasing Phi on (br, y).
       Raising y adds top mass.  For r2 > r1 the ratio F'_{r2}/F'_{r1} is
       nondecreasing in c (0, then (r1/r2)(c-b r2)/(c-b r1), then constant),
       which gives likelihood-ratio order.  So 1 - alpha is increasing in
       (r, y), and also 1 - alpha >= Phi(br).
 (iv)  beta is the F'-weighted mean of the decreasing G on (y v br, 4).  By
       the same argument it is decreasing in (r, y), and beta <= G(y v br).
 (v)   Poisson stochastic monotonicity.  If h(k,l) is nondecreasing in k and
       nonincreasing in l, then E h(Poi(A), Poi(A')) is nondecreasing in A and
       nonincreasing in A'.
So, for every (r, y) in the cell, with T(r,y) = psi(y) - 1/(3r):
    E D_+ >= E h(Poi(Ak_lo), Poi(Al_hi)),
    h(k,l) = (k a_lo - l bt_hi - 1 + T(r,y))_+.
 (vi)  x_+ >= x and x_+ >= 0.  So for ANY finite set of pairs (k,l):
    E D_+ >= sum_{(k,l)} p_k p_l (k a_lo - l bt_hi - 1 + T(r,y)).
       This is linear in T and is integrated exactly against r^(b-1):
    mass = (r1^b - r0^b)/b * (y1 - y0)
    Tint = (r1^b - r0^b)/b * (Psi(y1) - Psi(y0))
           - (y1 - y0)/3 * (r1^(b-1) - r0^(b-1))/(b-1)
       Psi is the antiderivative of psi:
           Psi(y) = 2y^2/3 - y        (y <= 2)
                  = y^2/2 + 4/(3y) - 2 (y >= 2).
       Contiguous l-windows are summed with finite Poisson prefix sums
       sum p_l and sum l p_l.

Floats are used ONLY to choose Poisson windows, which (k,l) terms to keep,
and to skip cells.  Every such choice gives a valid lower bound.  Truncations
in r, y, k and l only drop nonnegative gain.

Primitives of F' Phi used for alpha and beta:
    P1(c) = c^2/(6r) - b c/3                      on [br, 2]
    P2(c) = c/r - b ln c + 4/(3 r c) - 2b/(3c^2)  on [2, b]
    P3(c) = (1-r)/r (c + 4/(3c))                  on [b, inf)

Mesh format (--rmesh / --ymesh)
-------------------------------
Comma-separated contiguous segments "a:b:n:p".  Each segment has nodes
a + (b-a)(i/n)^p for i = 0..n (p a positive integer).  a and b are exact
decimals or fractions.
"""

import argparse
import math
import sys
from fractions import Fraction

from flint import arb, ctx

B = Fraction(11, 5)  # threshold coefficient before the candidate
FALLBACK = 2         # fallback coefficient; the law of c' above is for 2
LEVEL = 4            # upper z-level of the l-window


def qa(q):
    q = Fraction(q)
    return arb(q.numerator) / q.denominator


def exact_to_fraction(x):
    m, e = x.man_exp()
    m, e = int(m), int(e)
    if e >= 0:
        return Fraction(m * (1 << e))
    return Fraction(m, 1 << (-e))


def lo_max(x, floor_lo):
    """Exact lower bound: max(lower(x), floor_lo), or floor_lo if x is bad."""
    if x.is_finite():
        v = x.lower()
        if v > floor_lo:
            return v
    return floor_lo


def up_min(x, cap_hi):
    """Exact upper bound: min(upper(x), cap_hi), or cap_hi if x is bad."""
    if x.is_finite():
        v = x.upper()
        if v < cap_hi:
            return v
    return cap_hi


def phi_cdf(c):
    return c / 3 if c <= 2 else 1 - Fraction(4, 3) / (c * c)


def g_surv(c):
    return 1 - phi_cdf(c)


def psi_prim(y):
    if y <= 2:
        return Fraction(2, 3) * y * y - y
    return y * y / 2 + Fraction(4, 3) / y - 2


def fmt_up(q, d):
    n = -((-q.numerator * 10 ** d) // q.denominator)
    sgn = "-" if n < 0 else ""
    n = abs(n)
    return f"{sgn}{n // 10 ** d}.{n % 10 ** d:0{d}d}"


def fmt_down(q, d):
    return fmt_up(-q, d)[1:] if q > 0 else "-" + fmt_up(-q, d)


def parse_mesh(spec, name):
    nodes = []
    for seg in spec.split(","):
        parts = seg.strip().split(":")
        if len(parts) != 4:
            raise ValueError(f"{name}: segment '{seg}' is not a:b:n:p")
        a, b = Fraction(parts[0]), Fraction(parts[1])
        n, p = int(parts[2]), int(parts[3])
        if not (a < b and n >= 1 and p >= 1):
            raise ValueError(f"{name}: bad segment '{seg}'")
        pts = [a + (b - a) * Fraction(i, n) ** p for i in range(n + 1)]
        if nodes:
            if nodes[-1] != a:
                raise ValueError(f"{name}: segments must be contiguous")
            pts = pts[1:]
        nodes.extend(pts)
    return nodes


# ---------- float-only cutoff selection (any output is valid) ----------

def pois_window(a, logeps):
    if not a > 0.0:
        return 0, 0
    if a > 50.0:
        z = math.sqrt(-2.0 * logeps)
        s = math.sqrt(a)
        return max(0, int(math.floor(a - z * s))), int(math.ceil(a + z * s + z * z))
    la = math.log(a)

    def lp(n):
        return n * la - a - math.lgamma(n + 1.0)

    mode = int(a)
    hi = mode
    while lp(hi + 1) > logeps:
        hi += 1
    lo = mode
    while lo > 0 and lp(lo - 1) > logeps:
        lo -= 1
    return lo, hi


# ---------- rigorous Poisson pmf at an exact parameter ----------

_FACT = {}


def fact_arb(n):
    v = _FACT.get(n)
    if v is None:
        v = arb(math.factorial(n))
        _FACT[n] = v
    return v


def pois_pmf(A, lo, hi):
    if A == 0:
        return [arb(1) if n == 0 else arb(0) for n in range(lo, hi + 1)]
    if lo == 0:
        p = (-A).exp()
    else:
        p = (A.log() * lo - A).exp() / fact_arb(lo)
    out = [p]
    for n in range(lo, hi):
        p = p * A / (n + 1)
        out.append(p)
    return out


# ---------- cached constants, row edges and column edges ----------

class Consts:
    def __init__(self):
        self.zero = arb(0)
        self.b = qa(B)
        self.bm1 = qa(B - 1)
        self.lnb = self.b.log()
        self.ln2 = arb(2).log()
        # (P3(4) - P3(b)) / ((1-r)/r)
        self.tailc = qa(Fraction(13, 3) - B - Fraction(4, 3) / B)


class Row:
    pass


def make_row(r, K):
    R = Row()
    R.r = r
    ra = qa(r)
    R.rpb = ra ** K.b
    R.rpb1 = ra ** K.bm1
    R.one = (r == 1)
    if R.one:
        return R
    b = K.b
    inv = 1 / ra
    R.inv = inv
    R.lnr = ra.log()
    R.br = B * r
    R.bra = qa(R.br)
    R.f4 = 4 * inv - 4 + b * R.lnr                       # F(4)
    R.f4_hi = R.f4.upper()
    R.p1_2 = 2 * inv / 3 - 2 * b / 3                     # P1(2)
    R.p1br = -(b * b) * ra / 6                           # P1(br)
    R.p2br = b - b * (K.lnb + R.lnr) + 2 * inv * inv / (3 * b)  # P2(br)
    R.p2_2 = 8 * inv / 3 - b * K.ln2 - b / 6             # P2(2)
    R.p2b = b * inv - b * K.lnb + 4 * inv / (3 * b) - 2 / (3 * b)  # P2(b)
    R.tail = (inv - 1) * K.tailc                         # P3(4) - P3(b)
    if R.br < 2:
        jrow = R.p1_2 - R.p1br + R.p2b - R.p2_2 + R.tail
    else:
        jrow = R.p2b - R.p2br + R.tail
    R.phibr_lo = qa(phi_cdf(R.br)).lower()
    R.bt_row = up_min(1 - jrow / R.f4, qa(g_surv(R.br)).upper())
    return R


class Col:
    pass


def make_col(y, K):
    Q = Col()
    Q.y = y
    ya = qa(y)
    Q.ya = ya
    Q.lny = ya.log()
    Q.c1 = ya + 4 / (3 * ya)                       # P2(y) = inv*c1 - c2
    Q.c2 = K.b * Q.lny + 2 * K.b / (3 * ya * ya)
    Q.y2_6 = ya * ya / 6                           # P1(y) = inv*y2_6 - by3
    Q.by3 = K.b * ya / 3
    Q.g_hi = qa(g_surv(y)).upper()
    return Q


def make_node(R, Q, K):
    """Node (r, y) -> (Ak_lo, Al_hi, a_lo, bt_hi) as exact arbs, plus floats.

    a_lo <= 1 - alpha and bt_hi >= beta.
    """
    z = K.zero
    if R.one:
        return (z, 0.0, z, 0.0, z, 0.0, z, 0.0)
    y = Q.y
    if y > R.br:
        b = K.b
        w = Q.ya * R.inv / b
        lnw = Q.lny - K.lnb - R.lnr
        Fy = b * (w - 1 - lnw)
        p2y = R.inv * Q.c1 - Q.c2
        if y <= 2:
            d = Q.ya - R.bra
            num = d * d * R.inv / 6
        elif R.br >= 2:
            num = p2y - R.p2br
        else:
            num = R.p1_2 - R.p1br + p2y - R.p2_2
        a_lo = lo_max(num / Fy, R.phibr_lo)
        ak = Fy.lower() if Fy.is_finite() else z
        if not ak > 0:
            ak = z
        Al = R.f4 - Fy
        if y < 2:
            J = R.p1_2 - (Q.y2_6 * R.inv - Q.by3) + R.p2b - R.p2_2 + R.tail
        else:
            J = R.p2b - p2y + R.tail
        bt_hi = up_min(1 - J / Al, Q.g_hi)
        al_hi = up_min(Al, R.f4_hi)
    else:
        ak, a_lo, al_hi, bt_hi = z, z, R.f4_hi, R.bt_row
    return (ak, float(ak), al_hi, float(al_hi),
            a_lo, float(a_lo), bt_hi, float(bt_hi))


# ---------- cellwise pointwise lower gain, integrated exactly ----------

def cell_lower(n1, n0, mr, nr, dy, dpsi, ftbar, logeps):
    ak, fak = n1[0], n1[1]            # Ak at (r1, y0): minimum on the cell
    al, fal = n0[2], n0[3]            # Al at (r0, y0): maximum on the cell
    a, fa = n0[4], n0[5]              # 1 - alpha at (r0, y0): minimum
    bt, fbt = n0[6], n0[7]            # beta at (r0, y0): maximum
    k0, k1 = pois_window(fak, logeps)
    l0, l1 = pois_window(fal, logeps)
    if k1 * fa - 1.0 + ftbar - l0 * fbt <= 0.0:
        return None
    chosen = {}
    for k in range(k0, k1 + 1):
        num = k * fa - 1.0 + ftbar
        if num <= 0.0:
            continue
        m = l1 if fbt <= 0.0 else min(l1, math.ceil(num / fbt) - 1)
        if m >= l0:
            chosen[k] = m
    if not chosen:
        return None
    kmin, kmax = min(chosen), max(chosen)
    mmax = max(chosen.values())
    pl = pois_pmf(al, l0, mmax)
    cum0, cum1 = [], []
    s0, s1 = arb(0), arb(0)
    for idx, p in enumerate(pl):
        s0 += p
        s1 += p * (l0 + idx)
        cum0.append(s0)
        cum1.append(s1)
    pk = pois_pmf(ak, kmin, kmax)
    mass = mr * dy
    tint = mr * dpsi - dy * nr / 3
    step = a * mass
    btm = bt * mass
    x = (kmin * a - 1) * mass + tint
    total = arb(0)
    for k in range(kmin, kmax + 1):
        m = chosen.get(k)
        if m is not None:
            idx = m - l0
            total += pk[k - kmin] * (cum0[idx] * x - btm * cum1[idx])
        x += step
    return total


def main():
    ap = argparse.ArgumentParser(description="Arb verifier, one-veto Robbins policy")
    ap.add_argument("--rmesh", default="1/80:1/10:160:1,1/10:1:864:1")
    ap.add_argument("--ymesh", default="1:11/5:1024:1")
    ap.add_argument("--threshold", default="2.317776")
    ap.add_argument("--prec", type=int, default=128)
    ap.add_argument("--eps", type=float, default=1e-18,
                    help="float tail level used only to choose Poisson windows")
    ap.add_argument("--progress", action="store_true")
    args = ap.parse_args()

    if not (2 < B < LEVEL and FALLBACK == 2):
        raise SystemExit("derivation requires 2 < b < 4 and fallback 2")
    if not (0.0 < args.eps < 1.0):
        raise SystemExit("--eps must lie in (0, 1)")
    ctx.prec = args.prec
    rs = parse_mesh(args.rmesh, "rmesh")
    ys = parse_mesh(args.ymesh, "ymesh")
    if not (rs[0] > 0 and rs[-1] <= 1):
        raise SystemExit("r mesh must lie in (0, 1]")
    if not (ys[0] > 0 and ys[-1] <= B):
        raise SystemExit("y mesh must lie in (0, b]")
    thr = Fraction(args.threshold)
    logeps = math.log(args.eps)

    K = Consts()
    cols = [make_col(y, K) for y in ys]
    ny = len(ys) - 1
    dy = [qa(ys[j + 1] - ys[j]) for j in range(ny)]
    dps_q = [psi_prim(ys[j + 1]) - psi_prim(ys[j]) for j in range(ny)]
    dps = [qa(q) for q in dps_q]
    fpsibar = [float(dps_q[j] / (ys[j + 1] - ys[j])) for j in range(ny)]

    R0 = make_row(rs[0], K)
    N0 = [make_node(R0, Q, K) for Q in cols]
    total = arb(0)
    active = 0
    nrows = len(rs) - 1
    for i in range(nrows):
        R1 = make_row(rs[i + 1], K)
        N1 = [make_node(R1, Q, K) for Q in cols]
        mr = (R1.rpb - R0.rpb) / K.b
        nr = (R1.rpb1 - R0.rpb1) / K.bm1
        frq = float(nr) / (3.0 * float(mr))
        acc = arb(0)
        for j in range(ny):
            v = cell_lower(N1[j], N0[j], mr, nr, dy[j], dps[j],
                           fpsibar[j] - frq, logeps)
            if v is None or not v.is_finite():
                continue
            lv = v.lower()
            if lv > 0:
                acc += lv
                active += 1
        total += acc
        R0, N0 = R1, N1
        if args.progress:
            print(f"row {i + 1}/{nrows}", file=sys.stderr)

    gain_lo = total.lower()
    if not gain_lo.is_finite():
        raise SystemExit("non-finite gain enclosure")
    gain = exact_to_fraction(gain_lo)
    base = 1 + B / 2 + 1 / (B * B - 1)
    v_up = base - gain
    ok = v_up < thr

    print(f"b = {B}, fallback = {FALLBACK}, level = {LEVEL}, prec = {args.prec}")
    print(f"cells: {nrows} (r) x {ny} (y), active = {active}")
    print(f"r range [{rs[0]}, {rs[-1]}], y range [{ys[0]}, {ys[-1]}]")
    print(f"E[rank | always stop at candidate] = {base}")
    print(f"certified veto gain >= {fmt_down(gain, 15)}")
    print(f"certified V <= {fmt_up(v_up, 15)}")
    print(f"threshold        {args.threshold}")
    print("RESULT: CERTIFIED V < threshold" if ok else "RESULT: NOT CERTIFIED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
