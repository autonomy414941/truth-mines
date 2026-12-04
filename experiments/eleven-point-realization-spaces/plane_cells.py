"""Connected components of the complement U of a union of real plane curves, with a certificate.

The curves are the zero sets of irreducible integer polynomials f_1, ..., f_m in x and y.  The x-axis is cut at
every real root of the leading coefficients and discriminants in y, the pairwise resultants in y, and the
polynomials free of y.  Over each open interval ("strip") between consecutive cuts the real roots in y of the
f_i are continuous functions of x that never meet, so the cells {x in strip, y between consecutive roots}
("sectors") are connected and every component of U contains a sector.  The sign of f_i on a sector is read off at
any x of the strip from the sign of its leading coefficient and the number of its roots above the sector.

Two sectors of neighbouring strips are joined when a horizontal segment from one to the other avoids every curve,
which interval arithmetic (Arb, with subdivision) proves.  A segment that cannot be proved is not used, so joined
sectors always lie in one component; components may only be split too finely.  Real roots are isolated by Arb's
complex root finder, which returns each real root of a squarefree integer polynomial with imaginary part exactly
zero in a ball that contains no other root.
"""
import itertools
from fractions import Fraction

import flint


def exact(a):
    """An exact arb (radius zero) as a Fraction."""
    m, e = a.mid().man_exp()
    return Fraction(int(m)) * (Fraction(2) ** int(e))


def fmpq(v):
    return flint.fmpq(v.numerator, v.denominator)


def simplest_between(lo, hi):
    """The rational with the smallest denominator strictly between lo < hi (Stern-Brocot descent)."""
    import math
    fl = math.floor(lo)
    if fl + 1 < hi:
        return Fraction(fl + 1)
    if fl == lo and fl + 1 < hi:
        return Fraction(fl + 1)
    # lo and hi lie in [fl, fl + 1]: recurse on the reciprocals of the fractional parts
    a, b = lo - fl, hi - fl
    if a == 0:
        # (0, b): 1/k with k > 1/b
        return fl + Fraction(1, math.floor(1 / b) + 1)
    inner = simplest_between(1 / b, 1 / a)
    return fl + 1 / inner


def ball(r):
    """Rational interval [lo, hi] of a real arb ball."""
    mid, rad = exact(r.mid()), exact(r.rad())
    return mid - rad, mid + rad


def univariate(p, var):
    """Coefficients (lowest degree first) of a polynomial that involves only variable var (0 = x, 1 = y)."""
    d = p.degrees()[var]
    out = [0] * (d + 1)
    for e, c in p.to_dict().items():
        out[e[var]] += int(c)
    return flint.fmpz_poly(out)


def in_y(p):
    """Coefficients of p as a polynomial in y, each an fmpz_poly in x, lowest degree first."""
    d = p.degrees()[1]
    out = [[0] * (p.degrees()[0] + 1) for _ in range(d + 1)]
    for (ex, ey), c in p.to_dict().items():
        out[ey][ex] += int(c)
    return [flint.fmpz_poly(c) for c in out]


def at_x(coeffs, a):
    """The polynomial in y obtained by putting x = a (a Fraction), as an fmpz_poly with the same real roots
    and a positive multiple of the values."""
    vals = [Fraction(int(c(fmpq(a)).p), int(c(fmpq(a)).q)) for c in coeffs]
    den = 1
    for v in vals:
        den = den * v.denominator // __import__("math").gcd(den, v.denominator)
    return flint.fmpz_poly([int(v * den) for v in vals])


def real_roots(polys, prec=64):
    """Distinct real roots of nonzero integer polynomials as disjoint rational intervals [lo, hi], increasing,
    each with the index of a polynomial it is a root of."""
    factors = {}
    for i, p in enumerate(polys):
        if p.degree() < 1:
            continue
        for q, _ in p.factor()[1]:
            if q.degree() > 0:
                factors.setdefault(str(q), (q, i))
    while True:
        old = flint.ctx.prec
        flint.ctx.prec = prec
        try:
            out = []
            for q, i in factors.values():
                for z, _ in q.complex_roots():
                    if z.imag == 0:
                        lo, hi = ball(z.real)
                        out.append((lo, hi, q, i))
        finally:
            flint.ctx.prec = old
        out.sort(key=lambda r: (r[0], r[1]))
        if all(a[1] < b[0] for a, b in zip(out, out[1:])):
            return out
        prec *= 2
        if prec > 1 << 16:
            raise RuntimeError("roots not separated")


def refine(root, width):
    """Bisect the isolating interval of a simple root of q until it is narrower than width."""
    lo, hi, q, i = root
    sl = q(fmpq(lo))
    # a rational root at an end of its interval is the root itself
    if sl == 0:
        return (lo, lo, q, i)
    if q(fmpq(hi)) == 0:
        return (hi, hi, q, i)
    while hi - lo > width:
        mid = (lo + hi) / 2
        sm = q(fmpq(mid))
        if sm == 0:
            return (mid, mid, q, i)
        if (sm > 0) == (sl > 0):
            lo, sl = mid, sm
        else:
            hi = mid
    return (lo, hi, q, i)


def no_root_on(g, a, b, depth=14):
    """True if the polynomial g (fmpq_poly) is proved nonzero on [a, b] by interval evaluation."""
    g = flint.arb_poly([flint.arb(c) for c in g.coeffs()])
    stack = [(a, b, 0)]
    while stack:
        lo, hi, d = stack.pop()
        x = flint.arb(fmpq((lo + hi) / 2), fmpq((hi - lo) / 2))
        v = g(x)
        if v > 0 or v < 0:
            continue
        if d >= depth:
            return False
        mid = (lo + hi) / 2
        stack += [(lo, mid, d + 1), (mid, hi, d + 1)]
    return True


class Arrangement:
    def __init__(self, factors):
        """factors: distinct irreducible fmpz_mpoly in two variables (x, y), none constant."""
        self.factors = factors
        self.coeffs = [in_y(f) for f in factors]
        proj = []
        curved = [f for f in factors if f.degrees()[1] >= 1]
        for f, cs in zip(factors, self.coeffs):
            if f.degrees()[1] == 0:
                proj.append(univariate(f, 0))
            else:
                proj.append(cs[-1])
                if f.degrees()[1] >= 2:
                    proj.append(univariate(f.discriminant(f.context().names()[1]), 0))
        for f, g in itertools.combinations(curved, 2):
            proj.append(univariate(f.resultant(g, f.context().names()[1]), 0))
        crit = real_roots([p for p in proj if p != 0])
        self.crit = crit
        # narrow every cut so that points just outside it still lie in the neighbouring strips
        cuts = []
        for k, r in enumerate(crit):
            left = crit[k - 1][1] if k else None
            right = crit[k + 1][0] if k + 1 < len(crit) else None
            gaps = [g for g in ((r[0] - left) if left is not None else None,
                                (right - r[1]) if right is not None else None) if g is not None]
            gap = min(gaps) if gaps else Fraction(1)
            r = refine(r, gap / 64)
            w = (r[1] - r[0]) if r[1] > r[0] else gap / 64
            cuts.append((r[0] - w, r[1] + w))
        self.cuts = cuts
        # abscissae: each strip is sampled next to each of its ends
        self.abscissae = []
        if not cuts:
            self.abscissae.append((Fraction(0), Fraction(0)))
        else:
            self.abscissae.append((cuts[0][0] - 1, cuts[0][0]))
            for (a, b), (c, d) in zip(cuts, cuts[1:]):
                self.abscissae.append((b, c))
            self.abscissae.append((cuts[-1][1], cuts[-1][1] + 1))

    def window(self, k, level):
        """Abscissae on both sides of cut k, closer to it for higher levels, still inside the neighbouring strips."""
        crit = self.crit
        r = crit[k]
        gaps = [g for g in ((r[0] - crit[k - 1][1]) if k else None,
                            (crit[k + 1][0] - r[1]) if k + 1 < len(crit) else None) if g is not None]
        gap = (min(gaps) if gaps else Fraction(1)) / (64 * 16 ** level)
        r = refine(r, gap)
        w = (r[1] - r[0]) if r[1] > r[0] else gap
        return r[0] - w, r[1] + w

    def fibre(self, a):
        """Roots in y over x = a: list of (lo, hi, factor index) increasing, and leading coefficient signs."""
        polys = [at_x(cs, a) for cs in self.coeffs]
        roots = real_roots(polys)
        lead = []
        for f, cs, p in zip(self.factors, self.coeffs, polys):
            v = cs[-1](fmpq(a))
            lead.append((v > 0) - (v < 0))
        return roots, lead

    def sectors(self, a):
        """Sign vectors of the sectors over x = a (from below), and a rational height inside each."""
        roots, lead = self.fibre(a)
        above = [sum(1 for r in roots if r[3] == i) for i in range(len(self.factors))]
        signs, heights = [], []
        for k in range(len(roots) + 1):
            signs.append(tuple(lead[i] * (-1) ** above[i] for i in range(len(self.factors))))
            if k < len(roots):
                above[roots[k][3]] -= 1
        if roots:
            heights = ([Fraction(__import__("math").floor(roots[0][0]) - 1)]
                       + [simplest_between((2 * roots[k][1] + roots[k + 1][0]) / 3, (roots[k][1] + 2 * roots[k + 1][0]) / 3)
                          for k in range(len(roots) - 1)]
                       + [Fraction(__import__("math").ceil(roots[-1][1]) + 1)])
        else:
            heights = [Fraction(0)]
        return signs, heights, roots

    def segment_clear(self, p, q):
        """True if the closed segment from p to q (rational points) is proved to avoid every curve."""
        (x1, y1), (x2, y2) = p, q
        xt = flint.fmpq_poly([fmpq(x1), fmpq(x2 - x1)])
        yt = flint.fmpq_poly([fmpq(y1), fmpq(y2 - y1)])
        for cs in self.coeffs:
            g = flint.fmpq_poly([0])
            power = flint.fmpq_poly([1])
            for c in cs:
                g += flint.fmpq_poly(c)(xt) * power
                power *= yt
            if g == 0 or not no_root_on(g, Fraction(0), Fraction(1)):
                return False
        return True

    def components(self):
        """Sectors as (strip, index, sign vector, sample point) and a union-find label for each."""
        nodes, parent = {}, {}
        info = []
        self.segments = []
        for j, (left, right) in enumerate(self.abscissae):
            sl, hl, rl = self.sectors(left)
            sr, hr, rr = self.sectors(right) if right != left else (sl, hl, rl)
            if sl != sr:
                raise RuntimeError("sectors of a strip differ at its two ends")
            info.append((left, right, hl, rl, hr, rr))
            for k, s in enumerate(sl):
                nodes[(j, k)] = (s, (left, hl[k]))
                parent[(j, k)] = (j, k)

        def find(u):
            while parent[u] != u:
                parent[u] = parent[parent[u]]
                u = parent[u]
            return u

        for j in range(len(self.abscissae) - 1):
            xl, xr = info[j][1], info[j + 1][0]
            rl, rr = info[j][5], info[j + 1][3]
            hl, hr = info[j][4], info[j + 1][2]
            # straight segments between the sample points of sectors with the same signs
            for kl in range(len(hl)):
                for kr in range(len(hr)):
                    if nodes[(j, kl)][0] != nodes[(j + 1, kr)][0] or find((j, kl)) == find((j + 1, kr)):
                        continue
                    if self.segment_clear((xl, hl[kl]), (xr, hr[kr])):
                        parent[find((j, kl))] = find((j + 1, kr))
                        self.segments.append(((xl, hl[kl]), (xr, hr[kr])))
            # sectors with equal signs that are still apart: segments from abscissae closer to the cut
            for level in (1, 2, 3, 4):
                pairs = [(kl, kr) for kl in range(len(hl)) for kr in range(len(hr))
                         if nodes[(j, kl)][0] == nodes[(j + 1, kr)][0] and find((j, kl)) != find((j + 1, kr))]
                if not pairs:
                    break
                a, b = self.window(j, level)
                sa, ha, ra = self.sectors(a)
                sb, hb, rb = self.sectors(b)
                if sa != [nodes[(j, k)][0] for k in range(len(sa))] or sb != [nodes[(j + 1, k)][0] for k in range(len(sb))]:
                    raise RuntimeError("sectors changed inside a strip")
                for kl, kr in pairs:
                    if find((j, kl)) != find((j + 1, kr)) and self.segment_clear((a, ha[kl]), (b, hb[kr])):
                        parent[find((j, kl))] = find((j + 1, kr))
                        self.segments.append(((a, ha[kl]), (b, hb[kr])))
            # horizontal segments at every sample height
            for y in sorted(set(hl) | set(hr)):
                if any(r[0] <= y <= r[1] for r in rl + rr):
                    continue
                kl = sum(1 for r in rl if r[1] < y)
                kr = sum(1 for r in rr if r[1] < y)
                if nodes[(j, kl)][0] != nodes[(j + 1, kr)][0] or find((j, kl)) == find((j + 1, kr)):
                    continue
                if self.segment_clear((xl, y), (xr, y)):
                    parent[find((j, kl))] = find((j + 1, kr))
                    self.segments.append(((xl, y), (xr, y)))
        return {u: (nodes[u][0], nodes[u][1], find(u)) for u in nodes}
