#!/usr/bin/env python3
"""Independent verifier for the four-charge Maxwell counterexample certificate.

Claim: the Coulomb potential V(x) = sum_j q_j / |x - a_j| of the four positive point charges in
config.json has exactly N critical points in R^3, each with an invertible Hessian.

Certificate: a bisection tree over an initial box B0 that contains every charge, hence the convex
hull of the charges, which contains every critical point (each charge is positive).
Tree format: whitespace-separated tokens in preorder; '.' is an internal node, anything else is a
leaf tag.  Split rule (recomputed here, not read from the file): bisect the first coordinate of
maximal width at its exact midpoint; the lower half is visited first.
Leaf tags and the facts checked on the closed leaf box B:
  S<d>  n_d.(x - a_j) > 0 for all j and all x in B   (exact rationals) => n_d.grad V(x) < 0
  D<j>  q_j / max_B r_j^2 > sum_{k != j} q_k / min_B r_k^2  (exact rationals) => |grad V| > 0
  G<i>  the i-th component of grad V has constant sign on B (arb ball arithmetic)
  X     Krawczyk image K(B) is disjoint from B => no zero of grad V in B
  U     K(B) lies in the interior of B and ||I - M H(B)||_inf < 1
        => exactly one zero of grad V in B, with invertible Hessian.
Every point of B0 lies in some leaf; boxes overlap only on faces, and U-leaf roots lie in the
interior of their own box, so the number of critical points equals the number of U leaves.
"""
import json, sys
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec = 128


UNIT = arb(0.5, 0.5)   # exactly the interval [0, 1]


def fail(msg):
    print('FAIL:', msg); sys.exit(1)


def exact(fr):
    """arb enclosure of a rational (exact when the denominator is a power of two)."""
    return arb(fr.numerator) / arb(fr.denominator)


def amin(xs):
    m = xs[0]
    for x in xs[1:]:
        if x < m:
            m = x
    return m


def amax(xs):
    m = xs[0]
    for x in xs[1:]:
        if x > m:
            m = x
    return m


class I:
    """Closed interval [lo, hi] with exact arb endpoints; every operation rounds outward."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        self.lo = lo; self.hi = hi

    @staticmethod
    def of(x):          # from an arb ball or a rational
        b = exact(x) if isinstance(x, Fr) else x
        return I(b.lower(), b.upper())

    @staticmethod
    def span(lo, hi):   # from rational endpoints
        return I(exact(lo).lower(), exact(hi).upper())

    def __add__(self, o):
        return I((self.lo + o.lo).lower(), (self.hi + o.hi).upper())

    def __sub__(self, o):
        return I((self.lo - o.hi).lower(), (self.hi - o.lo).upper())

    def __mul__(self, o):
        c = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return I(amin([x.lower() for x in c]), amax([x.upper() for x in c]))

    def sq(self):
        c = [self.lo * self.lo, self.hi * self.hi]
        hi = amax([x.upper() for x in c])
        if self.lo <= 0 and self.hi >= 0:
            return I(arb(0), hi)
        return I(amin([x.lower() for x in c]), hi)

    def pos(self):
        return self.lo > 0

    def neg(self):
        return self.hi < 0

    def mag(self):      # upper bound for |x|
        return amax([abs(self.lo), abs(self.hi)])

    def inv_pow(self, k):
        """[lo, hi]^(-k/2) for a positive interval (decreasing function)."""
        assert self.pos()
        return I((self.hi.rsqrt() ** k).lower(), (self.lo.rsqrt() ** k).upper())


ZERO = I(arb(0), arb(0))


def r2_bounds(box, a):
    """exact minimum and maximum of |x - a|^2 over the box."""
    mn = Fr(0); mx = Fr(0)
    for i in range(3):
        lo = box[i][0] - a[i]; hi = box[i][1] - a[i]
        mx += max(lo * lo, hi * hi)
        if not lo <= 0 <= hi:
            mn += min(lo * lo, hi * hi)
    return mn, mx


class Config:
    def __init__(self, path):
        cfg = json.load(open(path))
        self.q = [Fr(c['q']) for c in cfg['charges']]
        self.a = [[Fr(t) for t in c['pos']] for c in cfg['charges']]
        self.box0 = [[Fr(cfg['box'][i][0]), Fr(cfg['box'][i][1])] for i in range(3)]
        self.Q = [I.of(v) for v in self.q]


def grad_hess(cfg, box):
    """interval enclosures of grad V and Hess V over a box given by rational endpoints
    (a degenerate box gives the values at a point)."""
    g = [ZERO] * 3; H = [[ZERO] * 3 for _ in range(3)]
    for q, a in zip(cfg.Q, cfg.a):
        mn, mx = r2_bounds(box, a)
        if not mn > 0:
            return None
        r2 = I.span(mn, mx)
        if not r2.pos():
            return None
        i3 = r2.inv_pow(3); i5 = r2.inv_pow(5)
        qi3 = q * i3; qi5 = q * i5; three_qi5 = I.of(Fr(3)) * qi5
        d = [I.span(box[i][0] - a[i], box[i][1] - a[i]) for i in range(3)]
        for i in range(3):
            g[i] = g[i] - qi3 * d[i]
            for j in range(3):
                t = three_qi5 * (d[i].sq() if i == j else d[i] * d[j])
                if i == j:
                    t = t - qi3
                H[i][j] = H[i][j] + t
    return g, H


def inv3(m):
    a, b, c = m[0]; d, e, f = m[1]; g, h, i = m[2]
    A = e * i - f * h; B = -(d * i - f * g); C = d * h - e * g
    det = a * A + b * B + c * C
    if det == 0:
        return None
    return [[A / det, -(b * i - c * h) / det, (b * f - c * e) / det],
            [B / det, (a * i - c * g) / det, -(a * f - c * d) / det],
            [C / det, -(a * h - b * g) / det, (a * e - b * d) / det]]


def krawczyk(cfg, box):
    c = [(box[i][0] + box[i][1]) / 2 for i in range(3)]
    at_c = grad_hess(cfg, [[v, v] for v in c]); on_X = grad_hess(cfg, box)
    if at_c is None or on_X is None:
        return None
    gc, Hc = at_c; HX = on_X[1]
    mid = lambda iv: float(((iv.lo + iv.hi) / 2).mid())
    Mf = inv3([[mid(Hc[i][j]) for j in range(3)] for i in range(3)])
    if Mf is None:
        return None
    M = [[I.of(arb(Mf[i][j])) for j in range(3)] for i in range(3)]   # any fixed matrix is allowed
    XC = [I.span(box[j][0] - c[j], box[j][1] - c[j]) for j in range(3)]
    K = []; rows = []
    for i in range(3):
        k = I.of(c[i])
        for l in range(3):
            k = k - M[i][l] * gc[l]
        row = arb(0)
        for j in range(3):
            e = I.of(Fr(1 if i == j else 0))
            for l in range(3):
                e = e - M[i][l] * HX[l][j]
            k = k + e * XC[j]
            row = row + e.mag()
        K.append(k); rows.append(row)
    return K, rows


def check_leaf(cfg, dirs, tag, box):
    kind, arg = tag[0], tag[1:]
    if kind == 'S':
        n = dirs[int(arg)]
        for a in cfg.a:   # minimum of the linear form n.(x - a) over the box, exactly
            m = sum((n[i] * ((box[i][0] if n[i] > 0 else box[i][1]) - a[i]) for i in range(3)), Fr(0))
            if not m > 0:
                return False
        return True
    if kind == 'D':
        j = int(arg)
        lhs = cfg.q[j] / r2_bounds(box, cfg.a[j])[1]
        rhs = Fr(0)
        for k in range(len(cfg.q)):
            if k != j:
                mn = r2_bounds(box, cfg.a[k])[0]
                if mn <= 0:
                    return False
                rhs += cfg.q[k] / mn
        return lhs > rhs
    if kind == 'G':
        i = int(arg)
        gh = grad_hess(cfg, box)
        return gh is not None and (gh[0][i].pos() or gh[0][i].neg())
    if tag in ('X', 'U'):
        r = krawczyk(cfg, box)
        if r is None:
            return False
        K, rows = r
        lo = [exact(box[i][0]) for i in range(3)]; hi = [exact(box[i][1]) for i in range(3)]
        if tag == 'X':
            return any(K[i].lo > hi[i] or K[i].hi < lo[i] for i in range(3))
        return all(K[i].lo > lo[i] and K[i].hi < hi[i] and rows[i] < 1 for i in range(3))
    return False


def main(argv):
    if len(argv) < 4:
        print('usage: check.py config.json dirs.json tree.txt [expected_count]'); return 2
    cfg = Config(argv[1])
    dirs = [[Fr(t) for t in d] for d in json.load(open(argv[2]))]
    toks = open(argv[3]).read().split()
    expect = int(argv[4]) if len(argv) > 4 else None
    if not all(q > 0 for q in cfg.q):
        fail('all charges must be positive (convex-hull lemma)')
    if len({tuple(p) for p in cfg.a}) != len(cfg.a):
        fail('charge positions must be distinct')
    for p in cfg.a:
        if not all(cfg.box0[i][0] < p[i] < cfg.box0[i][1] for i in range(3)):
            fail('a charge lies outside the initial box')
    stack = [cfg.box0]; ti = 0; counts = {}; roots = []
    while stack:
        box = stack.pop()
        if ti >= len(toks):
            fail('tree ended early')
        t = toks[ti]; ti += 1
        if t == '.':
            w = [box[i][1] - box[i][0] for i in range(3)]
            ax = w.index(max(w)); m = (box[ax][0] + box[ax][1]) / 2
            lo = [list(b) for b in box]; hi = [list(b) for b in box]
            lo[ax][1] = m; hi[ax][0] = m
            stack.append(hi); stack.append(lo)
            continue
        if not check_leaf(cfg, dirs, t, box):
            fail('token %d (%s) failed on box %s' % (ti, t, [[str(v) for v in b] for b in box]))
        counts[t[0]] = counts.get(t[0], 0) + 1
        if t == 'U':
            roots.append([float((b[0] + b[1]) / 2) for b in box])
    if ti != len(toks):
        fail('unused tree tokens')
    print('leaf tests passed:', dict(sorted(counts.items())))
    for r in sorted(roots, key=lambda v: (v[2], v[0], v[1])):
        print('critical point in box centred at', [round(v, 6) for v in r])
    n = len(roots)
    print('RESULT: exactly %d critical points, all nondegenerate' % n)
    if expect is not None and n != expect:
        fail('expected %d critical points, certificate gives %d' % (expect, n))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
