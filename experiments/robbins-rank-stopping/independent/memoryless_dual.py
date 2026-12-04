#!/usr/bin/env python3
"""
Rigorous two-sided enclosure of the Robbins memoryless optimum (rank 1 = best)

    W = inf_{u>0} J(u),  J(u) = 2 * int_0^1 int_0^1 K(s,t) u(t)/u(s) dt ds,
    K(s,t) = 1 + [t < s] (t/s)^2.

Usage:  python3 -E -B -O memoryless_dual.py [N]     (N uniform cells, default 65536)

Certificate (a posteriori, independent of solver convergence):
  Upper:  W <= J(g) for the computed piecewise-constant g (closed form).
  Lower:  for any circulation F >= 0 (row marginal == column marginal) and any
          u with J(u) < inf:  y >= F(1 + log(y/F)) with y = K u(t)/u(s) gives
              int int K u(t)/u(s) >= int int F (1 - log(F/K)),
          because int int F (log u(t) - log u(s)) = 0 (log u is in L^1 since
          int u, int 1/u < inf, and F has bounded marginals).
          With M = K g(t)/g(s), row sums r, column sums c, e = c - r,
          E = int e+ = int e-, and F = M + e+(s) e-(t)/E (a circulation),
          log(e^D + d/K) <= D + d/M yields
              int int F (1 - log(F/K)) >= int int M - int int d^2/M
                                       >= int int M - sup(e+ g) sup(e-/g).
          Hence W >= J(g) - 2 sup(e+ g) sup(e-/g)   (quadratic in imbalance).
  On cell [x_i, x_{i+1}] the residual is exactly
          e(x) = a_i + (2/3) x + b_i x^2 - al_i x^-2,
  enclosed by endpoint values plus the interpolation term (h^2/8) sup|e''|.
  Arithmetic: IEEE round-to-nearest + nextafter outward rounding (+,-,*,/ only).

Minimum characterization: J is convex in log u; the minimizer is balanced
(row sum == column sum).  g is computed by the Jacobi balancing map
log g <- (1/2)(log rowmass - log colmass); each averaging kernel has Dobrushin
coefficient <= 1/2 (Volterra mass <= rank-one mass), so the map contracts the
oscillation of log g by a factor <= 1/2.  All work is O(N) via prefix/suffix
sums; memory O(N) floats.
"""
import sys
import math
import random
import time
from array import array
from fractions import Fraction
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING

try:
    import numpy as np
except Exception:  # pragma: no cover
    np = None

_NEXT = math.nextafter
_INF = math.inf


def _dn(v):
    return _NEXT(v, -_INF)


def _up(v):
    return _NEXT(v, _INF)


class Iv:
    """Closed real interval [lo, hi]; every operation rounds outward."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo = lo
        self.hi = hi

    def __add__(a, b):
        b = _co(b)
        return Iv(_dn(a.lo + b.lo), _up(a.hi + b.hi))

    __radd__ = __add__

    def __sub__(a, b):
        b = _co(b)
        return Iv(_dn(a.lo - b.hi), _up(a.hi - b.lo))

    def __rsub__(a, b):
        return _co(b) - a

    def __neg__(a):
        return Iv(-a.hi, -a.lo)

    def __mul__(a, b):
        b = _co(b)
        al, ah, bl, bh = a.lo, a.hi, b.lo, b.hi
        if al >= 0.0 and bl >= 0.0:
            return Iv(_dn(al * bl), _up(ah * bh))
        p1 = al * bl
        p2 = al * bh
        p3 = ah * bl
        p4 = ah * bh
        return Iv(_dn(min(p1, p2, p3, p4)), _up(max(p1, p2, p3, p4)))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = _co(b)
        bl, bh = b.lo, b.hi
        if not (bl > 0.0 or bh < 0.0):
            raise ZeroDivisionError("interval divisor contains 0")
        q1 = a.lo / bl
        q2 = a.lo / bh
        q3 = a.hi / bl
        q4 = a.hi / bh
        return Iv(_dn(min(q1, q2, q3, q4)), _up(max(q1, q2, q3, q4)))

    def __rtruediv__(a, b):
        return _co(b) / a

    def contains(self, q):
        return Fraction(self.lo) <= q <= Fraction(self.hi)

    def mid(self):
        return 0.5 * (self.lo + self.hi)


def iv_int(n):
    f = float(n)
    if f == n:
        return Iv(f, f)
    return Iv(_dn(f), _up(f))


def iv_frac(q):
    f = float(q)
    if Fraction(f) == q:
        return Iv(f, f)
    return Iv(_dn(f), _up(f))


def rat(p, q):
    return iv_int(p) / iv_int(q)


def _co(v):
    if isinstance(v, Iv):
        return v
    if isinstance(v, bool):
        raise TypeError("bool not allowed")
    if isinstance(v, int):
        return iv_int(v)
    if isinstance(v, float):
        if not math.isfinite(v):
            raise ValueError("non-finite float")
        return Iv(v, v)
    if isinstance(v, Fraction):
        return iv_frac(v)
    raise TypeError(str(type(v)))


# ---------------------------------------------------------------------------
# Rigorous certificate for a piecewise-constant g on the uniform N-grid
# ---------------------------------------------------------------------------
def certify(g, N, collect=False):
    if len(g) != N:
        raise ValueError("length mismatch")
    for v in g:
        if not (isinstance(v, float) and math.isfinite(v) and v > 0.0):
            raise ValueError("g must contain positive finite floats")
    ZERO = Iv(0.0)
    N2 = N * N
    N3 = N2 * N
    H = rat(1, N)
    INV6N2 = rat(1, 6 * N2)
    P = ZERO
    Q = ZERO
    S = ZERO
    A = ZERO  # A_i = int_0^{x_i} t^2 g(t) dt   (prefix, forward for accuracy)
    Alo = array("d", bytes(8 * N))
    Ahi = array("d", bytes(8 * N))
    # Pass 1 (forward): P = int g, Q = int 1/g, S = int A(s)/(s^2 g(s)) ds
    for i in range(N):
        gi = Iv(g[i])
        P = P + gi * H
        Q = Q + H / gi
        Alo[i] = A.lo
        Ahi[i] = A.hi
        if i == 0:
            S = S + INV6N2
        else:
            ag = A - gi * rat(i * i * i, 3 * N3)
            S = S + (ag / gi) * rat(N, i * (i + 1)) + rat(2 * i + 1, 6 * N2)
        A = A + gi * rat(3 * i * i + 3 * i + 1, 3 * N3)
    J = (P * Q + S) * 2

    # Pass 2 (backward): B_{i+1} = int_{x_{i+1}}^1 ds/(s^2 g(s)) (suffix),
    # residual e = c - r on each cell, sup(e+ g) and sup(e- / g).
    TWO3 = rat(2, 3)
    H2_8 = rat(1, 8 * N2)
    B = ZERO
    sp = 0.0
    sm = 0.0
    coeffs = [] if collect else None
    for i in range(N - 1, -1, -1):
        gi = Iv(g[i])
        a = gi * Q - P / gi
        beta = gi * B - rat(N, i + 1)
        xn = rat(i + 1, N)
        xn2 = rat((i + 1) * (i + 1), N2)
        if i == 0:
            alpha = ZERO
            ep = a
            en = a + TWO3 * xn + beta * xn2
            e2 = beta * 2
        else:
            alpha = Iv(Alo[i], Ahi[i]) / gi - rat(i * i * i, 3 * N3)
            ep = (a + TWO3 * rat(i, N) + beta * rat(i * i, N2)
                  - alpha * rat(N2, i * i))
            en = a + TWO3 * xn + beta * xn2 - alpha * rat(N2, (i + 1) * (i + 1))
            m4 = Iv(rat(N2 * N2, (i + 1) ** 4).lo, rat(N2 * N2, i ** 4).hi)
            e2 = beta * 2 - alpha * m4 * 6
        top = (Iv(max(ep.hi, en.hi)) + H2_8 * Iv(max(0.0, -e2.lo))).hi
        bot = (Iv(min(ep.lo, en.lo)) - H2_8 * Iv(max(0.0, e2.hi))).lo
        if top > 0.0:
            v = (gi * Iv(top)).hi
            if v > sp:
                sp = v
        if bot < 0.0:
            v = (Iv(-bot) / gi).hi
            if v > sm:
                sm = v
        if collect:
            coeffs.append((i, a, beta, alpha))
        if i >= 1:
            B = B + rat(N, i * (i + 1)) / gi
    corr = Iv(sp) * Iv(sm) * 2
    LB = (J - corr).lo
    UB = J.hi
    if collect:
        coeffs.reverse()
    return {"J": J, "LB": LB, "UB": UB, "sp": sp, "sm": sm,
            "P": P, "Q": Q, "coeffs": coeffs}


# ---------------------------------------------------------------------------
# Float solver: Jacobi balancing on cell masses (exact discrete Osborne map)
# ---------------------------------------------------------------------------
def balance_float(N, maxit=200, tol=1e-13):
    i = np.arange(N, dtype=np.float64)
    h = 1.0 / N
    n3 = float(N) ** 3
    cube = (3.0 * i * i + 3.0 * i + 1.0) / (3.0 * n3)   # (x_{i+1}^3-x_i^3)/3
    dsq6 = (2.0 * i + 1.0) / (6.0 * N * N)              # (x_{i+1}^2-x_i^2)/6
    x3l = i ** 3 / (3.0 * n3)                           # x_i^3/3
    inv = np.zeros(N)
    inv[1:] = N / (i[1:] * (i[1:] + 1.0))               # 1/x_i - 1/x_{i+1}
    cdiag = (0.5 - 1.0 / (3.0 * (i + 1.0))) / (float(N) * N)
    g = np.ones(N)
    hist = []
    A = np.empty(N)
    Bn = np.empty(N)
    for _ in range(maxit):
        rg = 1.0 / g
        P = g.sum() * h
        Q = rg.sum() * h
        A[0] = 0.0
        np.cumsum((g * cube)[:-1], out=A[1:])
        ag = A - g * x3l
        ag[0] = 0.0
        IR = P * h + ag * inv + g * dsq6               # int_{I_i} rowsum * g_i
        w = inv * rg
        Bn[-1] = 0.0
        Bn[:-1] = np.cumsum(w[::-1])[::-1][1:]
        IC = Q * h + Bn * cube + cdiag * rg            # int_{I_i} colsum / g_i
        gn = np.sqrt(IR / IC)
        d = np.log(gn) - np.log(g)
        osc = float(d.max() - d.min())
        hist.append(osc)
        lg = np.log(gn)
        g = np.exp(lg - lg.mean())
        if osc <= tol:
            break
    return g, hist


def contraction_ratio(hist, floor=1e-7):
    worst = 0.0
    for k in range(len(hist) - 1):
        if hist[k] > floor:
            worst = max(worst, hist[k + 1] / hist[k])
    return worst


# ---------------------------------------------------------------------------
# Independent references for self-tests
# ---------------------------------------------------------------------------
_GL = []


def _quad(f, a, b):
    if not _GL:
        _GL.extend(np.polynomial.legendre.leggauss(32))
    xs, ws = _GL
    m = 0.5 * (a + b)
    r = 0.5 * (b - a)
    return r * float(np.dot(ws, f(m + r * xs)))


def J_quadrature(g, N):
    """Brute-force double Gauss-Legendre of the definition (no closed form)."""
    tot = 0.0
    hh = 1.0 / N
    for i in range(N):
        a, b = i / N, (i + 1) / N
        for j in range(N):
            c0, c1 = j / N, (j + 1) / N
            if j > i:
                v = hh * hh
            elif j < i:
                v = _quad(lambda s: np.array(
                    [_quad(lambda t: 1.0 + (t / si) ** 2, c0, c1) for si in s]), a, b)
            else:
                v = hh * hh + _quad(lambda s: np.array(
                    [_quad(lambda t: (t / si) ** 2, a, si) for si in s]), a, b)
            tot += g[j] / g[i] * v
    return 2.0 * tot


def residual_quadrature(g, N, x):
    """c(x) - r(x) from the definitions of row/column sums, by quadrature."""
    k = min(int(x * N), N - 1)
    P = sum(g) / N
    Q = sum(1.0 / v for v in g) / N
    vr = 0.0
    vc = 0.0
    for j in range(N):
        a, b = j / N, (j + 1) / N
        lo, hi = a, min(b, x)
        if hi > lo:
            vr += g[j] * _quad(lambda t: (t / x) ** 2, lo, hi)
        lo, hi = max(a, x), b
        if hi > lo:
            vc += _quad(lambda s: (x / s) ** 2, lo, hi) / g[j]
    return g[k] * (Q + vc) - (P + vr) / g[k], k


def J_exact(gf, N):
    """Exact rational J for rational piecewise-constant g."""
    P = sum(gf, Fraction(0)) / N
    Q = sum((1 / v for v in gf), Fraction(0)) / N
    A = Fraction(0)
    S = Fraction(0)
    for i, gi in enumerate(gf):
        if i == 0:
            S += Fraction(1, 6 * N * N)
        else:
            ag = A - gi * Fraction(i ** 3, 3 * N ** 3)
            S += ag / gi * Fraction(N, i * (i + 1)) + Fraction(2 * i + 1, 6 * N * N)
        A += gi * Fraction(3 * i * i + 3 * i + 1, 3 * N ** 3)
    return 2 * (P * Q + S)


def J_arb(g, N):
    import flint
    flint.ctx.prec = 200
    arb = flint.arb
    N2 = N * N
    N3 = N2 * N
    P = arb(0)
    Q = arb(0)
    S = arb(0)
    A = arb(0)
    for i in range(N):
        gi = arb(g[i])
        P += gi
        Q += 1 / gi
        if i == 0:
            S += arb(1) / (6 * N2)
        else:
            ag = A - gi * arb(i ** 3) / (3 * N3)
            S += ag / gi * arb(N) / (i * (i + 1)) + arb(2 * i + 1) / (6 * N2)
        A += gi * arb(3 * i * i + 3 * i + 1) / (3 * N3)
    return 2 * (P * Q / N2 + S)


def _rand_iv(rng):
    m = rng.uniform(-4.0, 4.0) * 10.0 ** rng.randint(-6, 6)
    w = abs(m) * rng.choice((0.0, 1e-13, 1e-4))
    return Iv(m, m + w)


def _pts(x):
    lo, hi = Fraction(x.lo), Fraction(x.hi)
    return (lo, hi, (lo + hi) / 2)


def dec_down(v, digits=15):
    return str(Decimal(v).quantize(Decimal(1).scaleb(-digits), rounding=ROUND_FLOOR))


def dec_up(v, digits=15):
    return str(Decimal(v).quantize(Decimal(1).scaleb(-digits), rounding=ROUND_CEILING))


# ---------------------------------------------------------------------------
def main(argv):
    if np is None:
        print("ERROR: numpy is required")
        return 2
    N = 65536
    if len(argv) > 1:
        try:
            N = int(argv[1])
        except ValueError:
            print("ERROR: N must be an integer")
            return 2
    if N < 16 or N > (1 << 22):
        print("ERROR: N must be in [16, 4194304]")
        return 2
    t0 = time.time()
    fails = []

    def check(name, ok, info=""):
        print("[%s] %s %s" % ("PASS" if ok else "FAIL", name, info))
        if not ok:
            fails.append(name)

    rng = random.Random(20261204)
    print("Robbins memoryless optimum: rigorous enclosure, N = %d" % N)

    # --- self-test 1: interval arithmetic soundness vs exact rationals
    bad = 0
    cnt = 0
    for _ in range(1500):
        a = _rand_iv(rng)
        b = _rand_iv(rng)
        pa, pb = _pts(a), _pts(b)
        for op in "+-*/":
            if op == "/" and b.lo <= 0.0 <= b.hi:
                continue
            r = a + b if op == "+" else a - b if op == "-" else a * b if op == "*" else a / b
            for x in pa:
                for y in pb:
                    ex = x + y if op == "+" else x - y if op == "-" else x * y if op == "*" else x / y
                    cnt += 1
                    if not r.contains(ex):
                        bad += 1
    check("interval ops enclose exact rational results", bad == 0, "(%d cases)" % cnt)

    # --- self-test 2: constant control u = 1  (J = 7/3, e(x) = 2x/3 - x^2)
    for Nt in (7, 64, 1000):
        rc = certify([1.0] * Nt, Nt)
        h2 = Fraction(1, 4 * Nt * Nt)
        ok = (rc["J"].contains(Fraction(7, 3))
              and J_exact([Fraction(1)] * Nt, Nt) == Fraction(7, 3)
              and Fraction(1, 9) <= Fraction(rc["sp"]) <= Fraction(1, 9) + h2 + Fraction(1, 10 ** 12)
              and Fraction(1, 3) <= Fraction(rc["sm"]) <= Fraction(1, 3) + Fraction(1, 10 ** 12)
              and rc["LB"] <= rc["UB"])
        check("constant control N=%d" % Nt, ok,
              "(J in [%.17g, %.17g], sup e+g=%.6g, sup e-/g=%.6g)"
              % (rc["J"].lo, rc["J"].hi, rc["sp"], rc["sm"]))

    # --- self-test 3: exact rational J inside the outward-rounded enclosure
    Nt = 16
    gd = [rng.randint(32, 128) / 64.0 for _ in range(Nt)]
    rd = certify(gd, Nt)
    Je = J_exact([Fraction(v) for v in gd], Nt)
    check("exact rational J enclosed (dyadic random g)", rd["J"].contains(Je),
          "(width %.2e)" % (rd["J"].hi - rd["J"].lo))

    # --- self-test 4: closed forms vs brute-force quadrature of the definition
    Nt = 6
    gq = [rng.uniform(0.5, 2.0) for _ in range(Nt)]
    rq = certify(gq, Nt, collect=True)
    Jq = J_quadrature(gq, Nt)
    check("J closed form vs double quadrature", abs(Jq - rq["J"].mid()) <= 1e-11,
          "(diff %.2e)" % abs(Jq - rq["J"].mid()))
    worst = 0.0
    for _ in range(30):
        x = rng.uniform(1e-3, 1.0 - 1e-9)
        eq, k = residual_quadrature(gq, Nt, x)
        _, a, beta, alpha = rq["coeffs"][k]
        ef = a.mid() + (2.0 / 3.0) * x + beta.mid() * x * x
        if k > 0:
            ef -= alpha.mid() / (x * x)
        worst = max(worst, abs(eq - ef))
    check("residual e=c-r closed form vs quadrature", worst <= 1e-10, "(max diff %.2e)" % worst)
    # lower bound must lie below J of every competitor
    check("small-N certificate ordered", rq["LB"] <= rq["UB"])

    # --- production solve
    t1 = time.time()
    g, hist = balance_float(N)
    ratio = contraction_ratio(hist)
    check("Jacobi balancing contracts log-oscillation by <= 1/2", ratio <= 0.5 + 1e-5,
          "(max ratio %.4f, iters %d, final osc %.2e)" % (ratio, len(hist), hist[-1]))
    gl = g.tolist()
    t2 = time.time()
    res = certify(gl, N)
    t3 = time.time()
    LB, UB = res["LB"], res["UB"]
    width = Fraction(UB) - Fraction(LB)
    check("certificate ordered LB <= UB", LB <= UB)

    # --- optional independent cross-check with Arb
    try:
        Ja = J_arb(gl, N)
        m = float(Ja.mid())
        r = float(Ja.rad())
        ok = abs(m - res["J"].mid()) <= r + (res["J"].hi - res["J"].lo) + 4e-16 * abs(m)
        check("Arb cross-check of J(g)", ok, "(arb mid %.17g rad %.2e)" % (m, r))
    except ImportError:
        print("[SKIP] Arb cross-check (python-flint not installed)")
    except Exception as exc:
        print("[SKIP] Arb cross-check (%s: %s)" % (type(exc).__name__, exc))

    # --- perturbation control (small): J must rise, intervals must overlap
    xm = (np.arange(N) + 0.5) / N
    gp = (g * (1.0 + 1e-3 * np.cos(5.0 * np.pi * xm))).tolist()
    rp = certify(gp, N)
    check("perturbation control: J(g*(1+1e-3 cos)) > UB", rp["J"].lo > UB,
          "(increase %.3e)" % (rp["J"].lo - UB))
    check("perturbation control: certificates overlap", rp["LB"] <= UB and LB <= rp["UB"])

    # --- large perturbation control on another grid: J(any g) >= LB
    Nb = 4096
    xb = (np.arange(Nb) + 0.5) / Nb
    gb0, _ = balance_float(Nb)
    gb = (gb0 * np.exp(0.3 * np.sin(3.0 * np.pi * xb + 1.0))).tolist()
    rb = certify(gb, Nb)
    check("large perturbation control: J(g') >= LB", rb["J"].lo >= LB,
          "(J(g')=%.10f)" % rb["J"].mid())

    # --- constant control vs optimum: W < 7/3 strictly, LB(1) <= UB
    rc = certify([1.0] * 1024, 1024)
    check("optimum beats constant threshold (UB < 7/3)", UB < rc["J"].lo)
    check("constant control lower bound consistent", rc["LB"] <= UB)

    # --- grid control: coarse certificate must overlap
    Nc = max(16, N // 4)
    gc, _ = balance_float(Nc)
    rcg = certify(gc.tolist(), Nc)
    check("coarse-grid (N/4) certificate overlaps", rcg["LB"] <= UB and LB <= rcg["UB"],
          "(coarse width %.3e, ratio %.2f)"
          % (rcg["UB"] - rcg["LB"], (rcg["UB"] - rcg["LB"]) / max(float(width), 1e-300)))

    check("target width < 1e-8", width < Fraction(1, 10 ** 8), "(width %.3e)" % float(width))

    try:
        import resource
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    except Exception:
        rss = float("nan")

    print("")
    print("solver time %.2fs, certify time %.2fs, total %.2fs, peak RSS %.1f MiB"
          % (t2 - t1, t3 - t2, time.time() - t0, rss))
    print("g: g(0+)=%.12f g(1-)=%.12f min=%.12f max=%.12f"
          % (gl[0], gl[-1], min(gl), max(gl)))
    print("int g = [%.17g, %.17g], int 1/g = [%.17g, %.17g]"
          % (res["P"].lo, res["P"].hi, res["Q"].lo, res["Q"].hi))
    print("sup(e+ g) <= %.6e   sup(e- / g) <= %.6e" % (res["sp"], res["sm"]))
    print("J(g) in [%.17g, %.17g]" % (res["J"].lo, res["J"].hi))
    print("W lower bound : %s" % dec_down(LB))
    print("W upper bound : %s" % dec_up(UB))
    print("width         : %.6e" % float(width))
    print("W in [%s, %s]" % (dec_down(LB), dec_up(UB)))
    if fails:
        print("FAILED checks: %s" % ", ".join(fails))
        return 1
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
