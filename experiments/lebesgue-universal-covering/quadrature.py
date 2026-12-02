"""Independent ball-arithmetic verifier for the continuous area of Gibbs's slant cover.

Geometry is transcribed from the public-domain Lebesgue.java (methods cover() and
image()).  The discrete Java area (n = 20000 image samples joined by unit-circle
arcs) is replaced by its continuous limit:

    A(slant) = 1/2 * sum of shoelace terms over the fixed vertices
             + 1/2 * int_0^1 cross(g(s), g'(s)) ds          (image curve)
             + fixed circular-segment areas,

where g(s) = image(s*cov13 + (1-s)*cov14).  The curve integral is enclosed with
Arb's acb.integral (Gauss-Legendre with complex-ellipse error bounds); every
variable square root passes the integrator's `analytic` flag, so a branch-cut
touch yields a non-finite ball instead of a wrong value.  g'(s) is obtained by
first-order forward-mode (dual number) analytic propagation over acb.

Usage: python3 quadrature.py
"""

import math
import sys

from flint import acb, arb, ctx, fmpq

PREC = 320
TOL_BITS = 200
PANELS = 64

TARGET = "1.549400933602341879"
TRIAL = "1.54940093360235"
REF = "1.5494"
BRACKET_LO = "1.549400933602341878"
BRACKET_HI = "1.549400933602341880"
CEILING = "0.844093594386489758783"
BRACKET_MARGIN = "6e-42"


def dec(s):
    """Exact rational from a decimal string."""
    if "e" in s:
        m, e = s.split("e")
        return dec(m) * fmpq(10) ** int(e)
    if "." not in s:
        return fmpq(int(s))
    a, b = s.split(".")
    return fmpq(int(a + b), 10 ** len(b))


# ---------------------------------------------------------------- dual numbers

class Dual:
    """First-order forward-mode value v + d*eps over acb."""

    __slots__ = ("v", "d")

    def __init__(self, v, d):
        self.v, self.d = v, d

    @staticmethod
    def _p(o):
        return o if isinstance(o, Dual) else Dual(o, 0)

    def __add__(self, o):
        o = Dual._p(o)
        return Dual(self.v + o.v, self.d + o.d)

    __radd__ = __add__

    def __sub__(self, o):
        o = Dual._p(o)
        return Dual(self.v - o.v, self.d - o.d)

    def __rsub__(self, o):
        return Dual._p(o) - self

    def __neg__(self):
        return Dual(-self.v, -self.d)

    def __mul__(self, o):
        o = Dual._p(o)
        return Dual(self.v * o.v, self.v * o.d + self.d * o.v)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Dual._p(o)
        q = self.v / o.v
        return Dual(q, (self.d - q * o.d) / o.v)

    def __rtruediv__(self, o):
        return Dual._p(o) / self


def dual_sqrt(analytic):
    def S(u):
        r = u.v.sqrt(analytic=analytic)
        return Dual(r, u.d / (2 * r))
    return S


def arb_sqrt(u):
    return u.sqrt()


def f_sqrt(u):
    return math.sqrt(u)


# ---------------------------------------------------------------- geometry
# Every helper is generic in the scalar type; sqrt is passed in explicitly.

def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dist2(a, b):
    d = sub(a, b)
    return dot(d, d)


def mid(a, b):
    return ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)


def on_line(a, b, s):            # a(1-s) + b s  (nearestPoint / radialPoint), centred form
    return (a[0] + s * (b[0] - a[0]), a[1] + s * (b[1] - a[1]))


def interp(a, b, s):             # s a + (1-s) b  (Java interp), centred form
    return (b[0] + s * (a[0] - b[0]), b[1] + s * (a[1] - b[1]))


def nearest(a, b, c):
    ab, ac = sub(a, b), sub(a, c)
    return on_line(a, b, dot(ab, ac) / dot(ab, ab))


def radial(a, b, c, S):
    ab, ac = sub(a, b), sub(a, c)
    A, B = dot(ab, ab), dot(ab, ac)
    k = cross(ab, ac)
    # B^2 - A*C with C = |ac|^2 - 1 equals A - cross(ab,ac)^2 (Lagrange identity)
    return on_line(a, b, (B + S(A - k * k)) / A)


def triangulate(a, b, S):
    d2 = dist2(a, b)
    d = S(d2)
    dx, dy = (b[0] - a[0]) / d, (b[1] - a[1]) / d
    l = S(1 - d2 / 4)
    mx, my = (a[0] + b[0]) / 2, (a[1] + b[1]) / 2
    return (mx - dy * l, my + dx * l)


def reflect(m, n, x):
    c = nearest(m, n, x)
    return (2 * c[0] - x[0], 2 * c[1] - x[1])


def meet(a, b, c, d):
    ab, cd, db = sub(a, b), sub(c, d), sub(d, b)
    return interp(a, b, cross(db, cd) / cross(ab, cd))


def right(a, b, S):
    dab2 = dist2(a, b)
    dxb = S(dab2 - 1)
    sn, cs = (dab2 - 1) / dab2, dxb / dab2
    ab = sub(a, b)
    return (b[0] + ab[0] * sn - ab[1] * cs, b[1] + ab[0] * cs + ab[1] * sn)


class Num:
    """Scalar backend: arb balls (exact constants) or floats (Java port check)."""

    def __init__(self, kind):
        self.kind = kind
        if kind == "arb":
            self.pi, self.S = arb.pi(), arb_sqrt
            self.c60, self.s60 = arb(1) / 2, arb(3).sqrt() / 2
            self.tan = lambda x: x.tan()
            self.conv = lambda q: arb(q)
        else:
            self.pi, self.S = math.pi, f_sqrt
            self.c60, self.s60 = math.cos(math.pi / 3), math.sin(math.pi / 3)
            self.tan = math.tan
            self.conv = float

    def edge(self, deg):
        return (self.conv(-0.5) if self.kind == "f" else arb(-1) / 2,
                self.tan(deg * self.pi / 180) / 2)

    def rot(self, p):
        return (self.c60 * p[0] - self.s60 * p[1], self.s60 * p[0] + self.c60 * p[1])


def polygon_n(N, first, step, count):
    pts = [first[0]] if step == 1 else list(first)
    while len(pts) < count:
        pts.append(N.rot(pts[len(pts) - step]))
    return pts


def hexagon(N):
    return polygon_n(N, [N.edge(30)], 1, 6)


def dodecagon(N, slant):
    return polygon_n(N, [N.edge(15 - slant / 2), N.edge(-15 - slant / 2)], 2, 12)


class Cover:
    """Fixed part of Gibbs's cover(slant)."""

    def __init__(self, N, slant):
        S = N.S
        self.N = N
        hx = self.hex = hexagon(N)
        d = self.dod = dodecagon(N, slant)
        d0 = dodecagon(N, 0 * slant)
        dm = dodecagon(N, -slant)
        c = {}
        c[0] = hx[0]
        c[1] = dm[1]
        c[2] = radial(d0[2], d0[1], d[6], S)
        X = meet(d[0], d[11], dm[0], dm[11])
        Y = radial(d[7], d[6], X, S)
        self.tri_checks = [dist2(Y, d[8])]
        c[3] = triangulate(Y, d[8], S)
        c[4] = nearest(d[1], d[2], d[8])
        c[5], c[6] = d[2], hx[2]
        G = radial(hx[2], hx[3], d[0], S)
        c[7] = G
        c[8] = nearest(d[5], d[6], d[0])
        c[9], c[10] = d[6], hx[4]
        c[11] = dm[9]
        Q = dm[5]
        self.tri_checks.append(dist2(d[2], Q))
        c[12] = triangulate(d[2], Q, S)
        M = mid(hx[1], hx[2])
        self.tri_checks.append(dist2(M, d0[5]))
        c[14] = triangulate(M, d0[5], S)
        # Java: angle(Q, c12, c14) >= 90  <=>  (c12-Q).(c12-c14) <= 0
        self.branch_dot = dot(sub(c[12], Q), sub(c[12], c[14]))
        if N.kind == "arb":
            if not (self.branch_dot > 0 or self.branch_dot <= 0):
                raise ValueError("angle branch at cov[13] not decided")
        self.obtuse = bool(self.branch_dot <= 0)
        c[13] = c[12] if self.obtuse else right(Q, c[14], S)
        c["end"] = nearest(hx[5], hx[0], G)
        self.c = c
        self.m, self.n = mid(hx[1], hx[2]), mid(hx[4], hx[5])

    def image(self, a, S, conv=lambda x: x):
        d = [tuple(conv(t) for t in p) for p in (self.dod[0], self.dod[1], self.dod[2],
                                                 self.dod[3], self.dod[4], self.dod[5])]
        b = radial(d[2], d[3], a, S)
        c = radial(d[5], d[4], a, S)
        dd = radial(d[1], d[0], c, S)
        e = triangulate(dd, b, S)
        m = tuple(conv(t) for t in self.m)
        n = tuple(conv(t) for t in self.n)
        return reflect(m, n, e), dist2(dd, b)


# ---------------------------------------------------------------- areas

def seg_area_arb(a, b):
    """Unit-circle segment on chord ab: (theta - sin theta)/2, theta = 2 asin(d/2)."""
    d2 = dist2(a, b)
    if d2 < 0 or not d2 > 0:
        # chord length containing 0: bound by monotonicity on [0, upper(d2)]
        up = arb(d2.mid() + d2.rad())
        t = 2 * (up.sqrt() / 2).asin()
        hi = (t - t.sin()) / 2
        return arb(hi / 2, hi / 2 + arb(2) ** -PREC)
    t = 2 * (d2.sqrt() / 2).asin()
    return (t - t.sin()) / 2


def seg_area_f(a, b):
    t = 2 * math.asin(math.sqrt(dist2(a, b)) / 2)
    return (t - math.sin(t)) / 2


class Verifier:
    def __init__(self, slant_q):
        self.cov = Cover(Num("arb"), arb(slant_q))
        c = self.cov.c
        for t in self.cov.tri_checks:
            assert t < 1, "fixed triangulate() distance not < 1"
        self.cA = {k: (acb(v[0]), acb(v[1])) for k, v in c.items()}
        self.dodA = [(acb(p[0]), acb(p[1])) for p in self.cov.dod]
        self.mA = (acb(self.cov.m[0]), acb(self.cov.m[1]))
        self.nA = (acb(self.cov.n[0]), acb(self.cov.n[1]))
        self.tri_bad = 0

    def curve(self, s, S):
        """g(s) and derivative as Dual pair (generic in sqrt)."""
        c13, c14 = self.cA[13], self.cA[14]
        z = (Dual(c14[0] + s * (c13[0] - c14[0]), c13[0] - c14[0]),
             Dual(c14[1] + s * (c13[1] - c14[1]), c13[1] - c14[1]))
        d = self.dodA
        b = radial(d[2], d[3], z, S)
        cc = radial(d[5], d[4], z, S)
        dd = radial(d[1], d[0], cc, S)
        e = triangulate(dd, b, S)
        return reflect(self.mA, self.nA, e), dist2(dd, b)

    def integrand(self, s, analytic):
        (x, y), _ = self.curve(s, dual_sqrt(analytic))
        return (x.v * y.d - y.v * x.d) / 2

    def check_triangulate_on_path(self, pieces=64):
        """Java triangulate() needs dist(d,b) < 1 along the whole real segment."""
        S = dual_sqrt(False)
        for i in range(pieces):
            s = acb(arb(fmpq(2 * i + 1, 2 * pieces), arb(1) / (2 * pieces)))
            _, d2 = self.curve(s, S)
            if not d2.v.real < 1:
                return False
        return True

    def area(self, tol_bits=TOL_BITS):
        c = self.cov.c
        g0, _ = self.cov.image(c[14], arb_sqrt)
        g1, _ = self.cov.image(c[13], arb_sqrt)
        self.g0, self.g1 = g0, g1
        ring = [c[i] for i in range(15)] + [g0, "CURVE", g1, c["end"]]
        shoelace = arb(0)
        pts = [p for p in ring if not isinstance(p, str)]
        for i in range(len(pts)):
            a, b = pts[i], pts[(i + 1) % len(pts)]
            if a is g0 and b is g1:
                continue          # replaced by the curve integral
            shoelace += cross(a, b)
        tol = arb(2) ** -tol_bits
        I = acb(0)
        for k in range(PANELS):    # explicit panels keep complex boxes small
            Ik = acb.integral(self.integrand, fmpq(k, PANELS), fmpq(k + 1, PANELS),
                              abs_tol=tol / PANELS, rel_tol=tol)
            if not (Ik.imag.contains(0) and Ik.real.is_finite()):
                raise ValueError("integral enclosure failed on panel %d: %s" % (k, Ik))
            I += Ik
        arcs = (seg_area_arb(c[1], c[2]) + seg_area_arb(c[3], c[4]) + seg_area_arb(c[7], c[8])
                + seg_area_arb(c[11], c[12]) + seg_area_arb(c[12], c[13])
                + seg_area_arb(c[14], g0)
                + seg_area_arb(g1, c["end"]))  # Java loop starts at i=15: no cap on 13->14
        self.integral = I.real
        return shoelace / 2 + I.real + arcs


def java_discrete_area(slant, n=20000):
    """Float port of Lebesgue.java main-loop area for a sanity comparison."""
    N = Num("f")
    cv = Cover(N, slant)
    c = cv.c
    p = [c[i] for i in range(15)]
    for i in range(1, n):
        s = i / (n - 1)
        p.append(cv.image(interp(c[13], c[14], s), f_sqrt)[0])
    p.append(c["end"])
    area = sum(cross(p[i], p[(i + 1) % len(p)]) for i in range(len(p))) / 2
    for i, j in ((1, 2), (3, 4), (7, 8), (11, 12), (12, 13)):
        area += seg_area_f(p[i], p[j])
    for i in range(15, len(p)):
        area += seg_area_f(p[i - 1], p[i])
    return area


# ---------------------------------------------------------------- checks

def s(x, d=48):
    return "%s  (radius %.2e)" % (x.mid().str(d), float(x.rad()))


def main():
    ctx.prec = PREC
    ok = True
    results = []

    def claim(name, cond, expect=True):
        nonlocal ok
        good = bool(cond) == expect
        ok &= good
        tag = "PASS" if good else "FAIL"
        kind = "" if expect else " [control: must be rejected]"
        results.append("%s  %s%s -> %s" % (tag, name, kind, "holds" if cond else "rejected"))

    A = {}
    for name, q in (("target", TARGET), ("trial", TRIAL), ("ref", REF),
                    ("lo", BRACKET_LO), ("hi", BRACKET_HI)):
        V = Verifier(dec(q))
        A[name] = V.area()
        print("A(%s = %s) = %s" % (name, q, s(A[name])))
        print("    branch: cov13 = %s, triangulate on path ok: %s, |g0-cov14|^2 = %s"
              % ("cov12 (angle>=90)" if V.cov.obtuse else "right(Q,cov14)",
                 V.check_triangulate_on_path(), V.cov.image(V.cov.c[14], arb_sqrt)[0] and
                 s(dist2(V.g0, V.cov.c[14]), 6)))
        if name == "target":
            VT = V
        assert V.check_triangulate_on_path()

    # internal consistency: derivative propagation vs central difference
    h = arb(2) ** -80
    s0 = acb(fmpq(37, 100))
    (x, y), _ = VT.curve(s0, dual_sqrt(False))
    (xp, _), _ = VT.curve(s0 + h, dual_sqrt(False))
    (xm, _), _ = VT.curve(s0 - h, dual_sqrt(False))
    fd = (xp.v - xm.v) / (2 * h)
    print("derivative check |x'(dual) - x'(fd)| =", s(abs(fd - x.d).real, 5))
    claim("dual derivative matches central difference to 1e-40",
          abs(fd - x.d).real < arb(10) ** -40)

    # quadrature-tolerance robustness: looser tolerance must overlap
    A_loose = Verifier(dec(TARGET)).area(tol_bits=120)
    claim("target enclosure at 2^-120 tol overlaps 2^-200 tol", A_loose.overlaps(A["target"]))

    # Java (n = 20000, double) port vs continuous limit
    jd = java_discrete_area(float(TARGET))
    print("Java-style discrete area (double, n=20000) = %.15f ; continuous - discrete = %.3e"
          % (jd, float(A["target"].mid()) - jd))
    claim("discrete Java port within 1e-9 of continuous", abs(float(A["target"].mid()) - jd) < 1e-9)

    ceil = arb(dec(CEILING))
    claim("A(target) < %s (strict upper)" % CEILING, A["target"] < ceil)
    claim("A(trial %s) < %s" % (TRIAL, CEILING), A["trial"] < ceil)
    dec_ref = A["ref"] - A["target"]
    print("decrease A(ref) - A(target) =", s(dec_ref, 30))
    claim("A(target) < A(ref) (positive decrease)", dec_ref > 0)

    margin = arb(dec(BRACKET_MARGIN))
    dlo, dhi = A["lo"] - A["target"], A["hi"] - A["target"]
    print("A(lo) - A(target) =", s(dlo, 12))
    print("A(hi) - A(target) =", s(dhi, 12))
    claim("A(lo) - A(mid) > 6e-42", dlo > margin)
    claim("A(hi) - A(mid) > 6e-42", dhi > margin)
    # continuity on [lo, hi]: the cov[13] branch is decided uniformly on the whole interval
    lo_q, hi_q = dec(BRACKET_LO), dec(BRACKET_HI)
    box = arb((lo_q + hi_q) / 2, (hi_q - lo_q) / 2)
    cb = Cover(Num("arb"), box)
    claim("cov[13] branch constant on [lo, hi] (dot > 0 uniformly)", cb.branch_dot > 0)

    # false-bound controls: each must be rejected by the same comparisons
    tight = arb(A["target"].mid()) - arb(10) ** -45
    claim("control: A(target) < A_mid - 1e-45", A["target"] < tight, expect=False)
    claim("control: A(ref %s) < %s" % (REF, CEILING), A["ref"] < ceil, expect=False)
    claim("control: A(lo) - A(mid) > 100 x actual", dlo > 100 * arb(dlo.mid()), expect=False)
    claim("control: ceiling shifted down by decrease, A(target) < ceil - 2*decrease",
          A["target"] < ceil - 2 * arb(dec_ref.mid()), expect=False)

    print()
    print("\n".join(results))
    print("\nOVERALL:", "ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
