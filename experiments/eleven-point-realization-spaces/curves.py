"""Exact components of 1-dimensional systems, with the normalized chirotope of each component.

Equations that are linear in a variable are solved for it, so the other variables become rational functions of the
free ones.  Points of the system where a denominator vanishes are checked separately: if none of them is a
realization, the realizations of the system are exactly the points of the reduced set at which no denominator and
no numerator of a basis bracket vanishes.  Two reduced shapes are handled:

  one free variable t:   the components are the open intervals between consecutive real roots of the
                         denominators and the numerators of the basis brackets;
  two free variables (x, y) and one equation h = A(x) y^2 + B(x) y + C(x):
                         over an interval of x where A and the discriminant D = B^2 - 4AC have no root and
                         D > 0 the curve has two arcs y = (-B +- sqrt(D)) / (2A); arcs over neighbouring
                         intervals are glued at the boundary points that are realizations.

Everything is decided in exact arithmetic: real roots of integer polynomials, signs at real algebraic numbers, and
signs of u + v sqrt(d) at rational x.
"""
import signal
import time
from fractions import Fraction

import sympy

from exact import RealRoot, X, real_roots, sqrt_sign
from realization_spaces import dimension
from rigid import Z, parametrize_ideal, realizations as rigid_realizations

Y = sympy.Symbol("y")
RABINOWITSCH_SECONDS = 20


class OutOfTime(Exception):
    """Raised when the time of a TimeLimit is up; limit is that TimeLimit."""

    def __init__(self, limit):
        super().__init__()
        self.limit = limit


class TimeLimit:
    """A block that raises OutOfTime(self) once the given number of seconds have passed.

    TimeLimit owns SIGALRM and its timer while a limit is open.  Limits nest: one SIGALRM timer is set for the
    earliest end among the open limits, and when it rings the outermost
    limit whose time is up is raised, once; the limits inside it are not raised any more, since its OutOfTime
    leaves their blocks.  A caller catches OutOfTime only when its limit is its own:

        limit = TimeLimit(s)
        try:
            with limit:
                ...
        except OutOfTime as e:
            if e.limit is not limit:
                raise
    """

    open_limits = []

    def __init__(self, seconds):
        self.seconds = seconds

    @classmethod
    def arm(cls):
        ends = [limit.end for limit in cls.open_limits if not limit.raised]
        signal.setitimer(signal.ITIMER_REAL, max(min(ends) - time.monotonic(), 1e-4) if ends else 0)

    @classmethod
    def ring(cls, *_):
        now = time.monotonic()
        for i, limit in enumerate(cls.open_limits):
            if not limit.raised and limit.end <= now:
                for inner in cls.open_limits[i:]:
                    inner.raised = True
                cls.arm()
                raise OutOfTime(limit)
        cls.arm()

    def __enter__(self):
        signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGALRM})
        signal.signal(signal.SIGALRM, TimeLimit.ring)
        self.end = time.monotonic() + self.seconds
        self.raised = False
        TimeLimit.open_limits.append(self)
        TimeLimit.arm()
        try:
            signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGALRM})
        except OutOfTime:
            # a limit ended while this one was entered: the block is not run and __exit__ is not called
            signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGALRM})
            TimeLimit.open_limits.remove(self)
            TimeLimit.arm()
            signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGALRM})
            raise
        return self

    def __exit__(self, *_):
        signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGALRM})
        try:
            TimeLimit.open_limits.remove(self)
            TimeLimit.arm()
        finally:
            signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGALRM})
        return False


def vanishes_on(G, gens, f):
    """True if f vanishes on the complex zero set of the ideal with lex Groebner basis G, as proved by f, f^2 or f^3
    reducing to 0 modulo G; False if that does not happen."""
    return any(sympy.reduced(f ** k, G, *gens, order="lex")[1] == 0 for k in (1, 2, 3))


def vanishes_on_by_rabinowitsch(G, gens, f, seconds):
    """True if 1 lies in the ideal of G and 1 - w f, so that f vanishes on the zero set of G; False if not, or if the
    Groebner basis takes longer than the given number of seconds."""
    w = sympy.Symbol("w")
    limit = TimeLimit(seconds)
    try:
        with limit:
            return list(sympy.groebner(G + [1 - w * f], *gens, w, order="grevlex")) == [1]
    except OutOfTime as e:
        if e.limit is not limit:
            raise
        return False


def eliminate(eqs, gens):
    """Solve equations that are linear in a variable, preferring constant and then short coefficients.
    Returns (free variables, remaining equations, [(variable, expression)], [denominators])."""
    eqs = [sympy.expand(e) for e in eqs]
    free = list(gens)
    subs, dens = [], []
    while True:
        pick = None
        for e in eqs:
            P = sympy.Poly(e, *gens)
            for x in free:
                if P.degree(x) == 1:
                    a = sympy.expand(e).coeff(x, 1)
                    score = (0 if a.is_number else 1, len(sympy.Poly(a, *gens).terms()), str(x))
                    if pick is None or score < pick[0]:
                        pick = (score, e, x, a)
        if pick is None:
            return free, eqs, subs, dens
        _, e, x, a = pick
        sol = sympy.together(-(sympy.expand(e - a * x)) / a)
        if not a.is_number:
            dens.append(a)
        eqs = [g for g in (sympy.expand(sympy.numer(sympy.together(f.subs(x, sol)))) for f in eqs if f is not e) if g != 0]
        subs = [(y, sympy.together(s.subs(x, sol))) for y, s in subs] + [(x, sol)]
        dens = [sympy.numer(sympy.together(d.subs(x, sol))) for d in dens]
        free.remove(x)


def frac(q):
    return Fraction(int(q.p), int(q.q))


def rational_between(lo, hi):
    """A simple rational strictly between lo < hi."""
    if not lo < hi:
        raise RuntimeError("isolating intervals touch")
    d = 1
    while True:
        for k in range(int((lo * d) // 1) - 1, int((hi * d) // 1) + 2):
            v = Fraction(k, d)
            if lo < v < hi:
                return v
        d *= 2


class Piece:
    """The realizations of one 1-dimensional system, reduced by linear elimination."""

    def __init__(self, space, system):
        self.space = space
        gens = list(space.gens[:space.k])
        eqs = [space.sym(f) for f in system["factors"]]
        self.free, rem, subs, dens = eliminate(eqs, gens)
        self.subs = dict(subs)
        self.system = system
        self.dens = [d for d in dens if not d.is_number]
        self.status = "ok"
        self.brs, self.removed, self.rem = {}, set(), []
        if any(d == 0 for d in dens):
            # every point of the system lies where some elimination coefficient vanishes: only exceptional points
            self.status = "empty: an elimination coefficient vanishes on the system"
            return
        # brackets as rational functions of the free variables
        full = {g: self.subs.get(g, g) for g in gens}
        for t, p in space.brackets.items():
            e = sympy.together(space.sym(p).subs(full, simultaneous=True))
            num, den = sympy.fraction(e)
            self.brs[t] = (sympy.expand(num), sympy.expand(den))
            if t not in space.nb and self.brs[t][0] == 0:
                self.status = "empty: a basis bracket vanishes on the system"
        for t, (num, den) in self.brs.items():
            for part in (den,) if t in space.nb else (num, den):
                if not part.is_number:
                    for f, _ in sympy.factor_list(part)[1]:
                        if not f.is_number:
                            self.removed.add(sympy.expand(f))
        for d in self.dens:
            for f, _ in sympy.factor_list(d)[1]:
                if not f.is_number:
                    self.removed.add(sympy.expand(f))
        # factors of the remaining equations that never vanish on realizations are dropped
        for e in rem:
            fs = [sympy.expand(f) for f, _ in sympy.factor_list(e)[1] if not f.is_number]
            keep = [f for f in fs if f not in self.removed and sympy.expand(-f) not in self.removed]
            if not keep:
                if self.status == "ok":
                    self.status = "empty: a remaining equation has only nonvanishing factors"
            elif len(keep) > 1:
                if self.status == "ok":
                    self.status = "unhandled: a remaining equation is reducible"
            else:
                self.rem.append(keep[0])
    def exceptional_realizations(self):
        """Realizations of the system at which a denominator of the elimination vanishes, or None if undecided.
        A positive-dimensional exceptional set counts as empty when some nonvanishing factor vanishes on all of it: a
        power of the factor lies in its ideal, or 1 lies in the ideal together with 1 - w f (Rabinowitsch), within a
        time limit.  A test that fails or runs out of time leaves the set undecided, which is safe."""
        gens = list(self.space.gens[:self.space.k])
        found = 0
        for d in self.dens_original():
            eqs = [self.space.sym(f) for f in self.system["factors"]] + [d]
            G = list(sympy.groebner(eqs, *gens, order="lex"))
            if G == [1]:
                continue
            if dimension(G, gens) == 0:
                pts = rigid_realizations(self.space, G)
                if pts is None:
                    return None
                found += len(pts)
                continue
            nonzero = [self.space.sym(f) for f in sorted(self.space.nonzero)]
            if not any(vanishes_on(G, gens, f) for f in nonzero) and not any(
                    vanishes_on_by_rabinowitsch(G, gens, f, RABINOWITSCH_SECONDS) for f in nonzero):
                return None
        return found

    def dens_original(self):
        """Denominators as polynomials in the original variables (before back substitution)."""
        gens = list(self.space.gens[:self.space.k])
        eqs = [sympy.expand(self.space.sym(f)) for f in self.system["factors"]]
        free = list(gens)
        out = []
        while True:
            pick = None
            for e in eqs:
                P = sympy.Poly(e, *gens)
                for x in free:
                    if P.degree(x) == 1:
                        a = sympy.expand(e).coeff(x, 1)
                        score = (0 if a.is_number else 1, len(sympy.Poly(a, *gens).terms()), str(x))
                        if pick is None or score < pick[0]:
                            pick = (score, e, x, a)
            if pick is None:
                return out
            _, e, x, a = pick
            if not a.is_number:
                out.append(a)
            sol = sympy.together(-(sympy.expand(e - a * x)) / a)
            eqs = [g for g in (sympy.expand(sympy.numer(sympy.together(f.subs(x, sol)))) for f in eqs if f is not e) if g != 0]
            free.remove(x)

    def chirotope_at_rational(self, values):
        raw = {}
        for t, (num, den) in self.brs.items():
            if t in self.space.nb:
                raw[t] = 0
                continue
            v = frac(sympy.Rational(num.subs(values))) if num.free_symbols else frac(sympy.Rational(num))
            w = frac(sympy.Rational(den.subs(values))) if den.free_symbols else frac(sympy.Rational(den))
            raw[t] = ((v > 0) - (v < 0)) * ((w > 0) - (w < 0))
        if any(raw[t] == 0 for t in raw if t not in self.space.nb):
            return None
        return self.space.normalized(raw)

    def components_one_free(self):
        t = self.free[0]
        roots = real_roots(*[f.subs(t, X) for f in self.removed])
        cuts = [None] + roots + [None]
        comps = []
        for left, right in zip(cuts, cuts[1:]):
            lo = None if left is None else left.hi
            hi = None if right is None else right.lo
            if lo is None and hi is None:
                v = Fraction(0)
            elif lo is None:
                v = hi - 1
            elif hi is None:
                v = lo + 1
            else:
                v = rational_between(lo, hi)
            chi = self.chirotope_at_rational({t: sympy.Rational(v.numerator, v.denominator)})
            if chi is None:
                raise RuntimeError("sample point is not a realization")
            comps.append(chi)
        return comps




def sign_at(root, poly_x):
    """Sign of a polynomial in X at a RealRoot."""
    return root.sign(sympy.expand(poly_x))


def sign_rational(p, values):
    v = p.subs(values) if p.free_symbols else p
    v = frac(sympy.Rational(v))
    return (v > 0) - (v < 0)


class Quadratic:
    """A curve h = A(x) y^2 + B(x) y + C(x) = 0 with removed points, decomposed into components."""

    def __init__(self, piece):
        self.piece = piece
        h = piece.rem[0]
        a, b = piece.free
        if sympy.Poly(h, b).degree() == 2:
            self.x, self.y = a, b
        elif sympy.Poly(h, a).degree() == 2:
            self.x, self.y = b, a
        else:
            raise ValueError("not quadratic in a free variable")
        if len(sympy.factor_list(h)[1]) != 1 or sympy.factor_list(h)[1][0][1] != 1:
            raise ValueError("the curve is reducible")
        P = sympy.Poly(h, self.y)
        self.A, self.B, self.C = (sympy.expand(c) for c in P.all_coeffs())
        self.h = h
        self.D = sympy.expand(self.B ** 2 - 4 * self.A * self.C)

    def ux(self, e):
        return sympy.expand(e.subs(self.x, X))

    def removed_at(self, c, g):
        """Labels of the curve points over x = c at which g vanishes: +1 and -1 for the two branches, 0 for the
        double point, the finite branch where A(c) = 0.  Decided exactly at the real algebraic number c."""
        if self.y not in g.free_symbols:
            return {1, -1, 0} if sign_at(c, self.ux(g)) == 0 else set()
        if sign_at(c, self.ux(self.A)) == 0:
            # the only point is y0 = -C/B; B(c) != 0 here
            d = sympy.Poly(g, self.y).degree()
            num = sympy.expand(sympy.together(g.subs(self.y, -self.C / self.B) * self.B ** d))
            if sign_at(c, self.ux(num)) != 0:
                return set()
            return {1 if sign_at(c, self.ux(self.B)) > 0 else -1}
        # on the curve, A^k g = r1 y + r0 with A(c) != 0
        r = sympy.Poly(sympy.prem(g, self.h, self.y), self.y)
        cs = r.all_coeffs()
        r1, r0 = (sympy.expand(cs[0]), sympy.expand(cs[1])) if r.degree() == 1 else (sympy.Integer(0), sympy.expand(cs[-1]))
        if sign_at(c, self.ux(self.D)) == 0:
            return {0} if sign_at(c, self.ux(2 * self.A * r0 - r1 * self.B)) == 0 else set()
        if sign_at(c, self.ux(r1)) == 0:
            return {1, -1} if sign_at(c, self.ux(r0)) == 0 else set()
        # r1 (-B + w sqrt D) + 2 A r0 = 0  <=>  w sqrt D = (r1 B - 2 A r0) / r1
        e = sympy.expand(r1 * self.B - 2 * self.A * r0)
        if sign_at(c, self.ux(e * e - r1 * r1 * self.D)) != 0:
            return set()
        return {sign_at(c, self.ux(e)) * sign_at(c, self.ux(r1))}

    def chirotope(self, xs, branch):
        """Normalized chirotope at the rational x = xs on the given branch."""
        p = self.piece
        sp = p.space
        As, Bs, Cs = (frac(sympy.Rational(v.subs(self.x, xs))) for v in (self.A, self.B, self.C))
        Ds = Bs * Bs - 4 * As * Cs
        hs = sympy.Poly(self.h.subs(self.x, xs), self.y)
        raw = {}
        for t, (num, den) in p.brs.items():
            if t in sp.nb:
                raw[t] = 0
                continue
            val = 1
            for part in (num, den):
                r = sympy.Poly(part.subs(self.x, xs), self.y).rem(hs) if self.y in part.free_symbols else sympy.Poly(part.subs(self.x, xs), self.y)
                cs = [frac(sympy.Rational(c)) for c in r.all_coeffs()]
                r1, r0 = (cs[0], cs[1]) if len(cs) == 2 else (Fraction(0), cs[-1] if cs else Fraction(0))
                u = r1 * (-Bs) / (2 * As) + r0
                v = branch * r1 / (2 * As)
                val *= sqrt_sign(u, v, Ds)
            raw[t] = val
        if any(raw[t] == 0 for t in raw if t not in sp.nb):
            return None
        return sp.normalized(raw)

    def point_chirotope(self, c):
        """Normalized chirotope at the double point (c, -B/(2A)), or None if it is not a realization."""
        sp = self.piece.space
        y0 = -self.B / (2 * self.A)
        raw = {}
        for t, (num, den) in self.piece.brs.items():
            if t in sp.nb:
                raw[t] = 0
                continue
            val = 1
            for part in (num, den):
                e = sympy.together(part.subs(self.y, y0))
                n_, d_ = sympy.fraction(e)
                val *= sign_at(c, self.ux(n_)) * sign_at(c, self.ux(d_))
            raw[t] = val
        if any(raw[t] == 0 for t in raw if t not in sp.nb):
            return None
        return sp.normalized(raw)

    def components(self):
        polys = [self.ux(self.A), self.ux(self.D)]
        for g in self.piece.removed:
            if self.y in g.free_symbols:
                polys.append(self.ux(sympy.resultant(self.h, g, self.y)))
            else:
                polys.append(self.ux(g))
        crit = real_roots(*[q for q in polys if not sympy.sympify(q).is_number])
        cuts = [None] + crit + [None]
        samples = []
        for left, right in zip(cuts, cuts[1:]):
            lo = None if left is None else left.hi
            hi = None if right is None else right.lo
            if lo is None and hi is None:
                v = Fraction(0)
            elif lo is None:
                v = hi - 1
            elif hi is None:
                v = lo + 1
            else:
                v = rational_between(lo, hi)
            samples.append(sympy.Rational(v.numerator, v.denominator))
        parent = {}

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        def union(a, b):
            parent[find(a)] = find(b)

        chis = {}
        for i, xs in enumerate(samples):
            if sign_rational(self.D, {self.x: xs}) > 0:
                for b in (1, -1):
                    node = (i, b)
                    parent[node] = node
                    chi = self.chirotope(xs, b)
                    if chi is None:
                        raise RuntimeError("arc sample is not a realization")
                    chis[node] = chi
        isolated = []
        for j, c in enumerate(crit):
            L, R = j, j + 1
            sA = sign_at(c, self.ux(self.A))
            if sA == 0 and sign_at(c, self.ux(self.B)) == 0:
                # h is irreducible, so C(c) != 0: the curve has no point over x = c
                continue
            sD = sign_at(c, self.ux(self.D))
            removed = set()
            for g in self.piece.removed:
                removed |= self.removed_at(c, g)
            if sA == 0:
                f = 1 if sign_at(c, self.ux(self.B)) > 0 else -1
                if f not in removed and (L, f) in parent and (R, f) in parent:
                    union((L, f), (R, f))
            elif sD > 0:
                for b in (1, -1):
                    if b not in removed and (L, b) in parent and (R, b) in parent:
                        union((L, b), (R, b))
            elif sD == 0:
                if 0 in removed:
                    continue
                chi = self.point_chirotope(c)
                if chi is None:
                    continue
                incident = [n for n in ((L, 1), (L, -1), (R, 1), (R, -1)) if n in parent]
                if not incident:
                    isolated.append(chi)
                for n in incident[1:]:
                    union(incident[0], n)
        comps = {}
        for node in parent:
            comps.setdefault(find(node), set()).add(chis[node])
        self.trace = {"crit": crit, "samples": samples, "chis": chis, "roots": {n: find(n) for n in parent}}
        if any(len(v) != 1 for v in comps.values()):
            raise RuntimeError("a component carries two chirotopes")
        return [next(iter(v)) for v in comps.values()] + isolated


def box_nonzero(g, x, y, rx, ry, rounds=60):
    """True if g(rx, ry) != 0 is proved by interval evaluation on refined isolating boxes of two RealRoots."""
    coeffs = [[frac(c) for c in sympy.Poly(a, x).all_coeffs()] if a.free_symbols else [frac(sympy.Rational(a))]
              for a in sympy.Poly(g, y).all_coeffs()]
    from exact import interval_eval
    for _ in range(rounds):
        lo, hi = Fraction(0), Fraction(0)
        for cs in coeffs:
            # Horner step in y: [lo, hi] * [ry.lo, ry.hi] + a(x)
            cands = (lo * ry.lo, lo * ry.hi, hi * ry.lo, hi * ry.hi)
            a_lo, a_hi = interval_eval(cs, rx.lo, rx.hi)
            lo, hi = min(cands) + a_lo, max(cands) + a_hi
        if lo > 0 or hi < 0:
            return True
        rx.refine()
        ry.refine()
    return False


class VerticalLines:
    """A curve h(x) = 0 free of y: vertical lines x = r, on which y is the parameter.

    On each line the realizations are the points (r, y) at which no removed polynomial vanishes.  A removed g
    vanishes at (r, y) only if y is a real root of the norm Res_x(h, g); such a root is dropped when interval
    arithmetic proves g(r, y) != 0, and otherwise kept as a cut, which can only split a component.
    """

    def __init__(self, piece):
        self.piece = piece
        h = piece.rem[0]
        a, b = piece.free
        self.x, self.y = (a, b) if b not in h.free_symbols else (b, a)
        if self.y in h.free_symbols:
            raise ValueError("not a union of vertical lines")
        self.h = h

    def components(self):
        p, sp = self.piece, self.piece.space
        x, y = self.x, self.y
        out = []
        for r in real_roots(self.h.subs(x, X)):
            if any(sympy.div(sympy.expand(p.brs[t][0]), self.h, x, y)[1] != 0 for t in sp.nb):
                raise RuntimeError("a non-basis bracket does not vanish on the line")
            line_removed = False
            norms = []
            for g in p.removed:
                if y not in g.free_symbols:
                    if r.sign(g.subs(x, X)) == 0:
                        line_removed = True
                    continue
                norms.append((g, sympy.expand(sympy.resultant(self.h, g, x)).subs(y, X)))
            if line_removed:
                continue
            # every point of the line where a removed factor vanishes has y among the real roots of the norms;
            # a root is a cut unless every factor whose norm vanishes there is proved nonzero at it
            candidates = real_roots(*[nm for _, nm in norms if nm.free_symbols]) if norms else []
            cuts = []
            for ry in candidates:
                for g, nm in norms:
                    if nm.free_symbols and ry.sign(nm) == 0 and not box_nonzero(g, x, y, RealRoot(r.m, r.lo, r.hi), ry):
                        cuts.append(ry)
                        break
            bounds = [None] + cuts + [None]
            for left, right in zip(bounds, bounds[1:]):
                lo = None if left is None else left.hi
                hi = None if right is None else right.lo
                if lo is None and hi is None:
                    v = Fraction(0)
                elif lo is None:
                    v = hi - 1
                elif hi is None:
                    v = lo + 1
                else:
                    v = rational_between(lo, hi)
                ys = sympy.Rational(v.numerator, v.denominator)
                raw = {}
                for t, (num, den) in p.brs.items():
                    if t in sp.nb:
                        raw[t] = 0
                        continue
                    raw[t] = r.sign(sympy.expand(num.subs(y, ys)).subs(x, X)) * r.sign(sympy.expand(den.subs(y, ys)).subs(x, X))
                if any(raw[t] == 0 for t in raw if t not in sp.nb):
                    raise RuntimeError("sample point on a vertical line is not a realization")
                out.append(sp.normalized(raw))
        return out


class Undecided(Exception):
    """A curve whose components the method cannot decide."""


class PlaneCurve:
    """An irreducible curve h(x, y) = 0 of any degree with removed points, decomposed into components.

    The x-axis is cut at the real roots of the leading coefficient and the discriminant of h in y, and of the
    resultants in y of h with the removed factors.  Over an open interval between cuts the real roots of h in y are
    disjoint continuous arcs on which no removed factor vanishes, and the chirotope of an arc is decided at a
    rational x.  The real points of the curve over a cut c have y among the real roots of N(y) = Res_x(m(x), h(x, y)),
    where m is the polynomial of c.  Rational separators between these roots are proved free of the curve for x in a
    neighbourhood [xl, xr] of c, so they cut the strip into bands.  An arc that is in a bounded band at xl or xr stays
    in it and converges to the only possible curve point P of the band, which is then a point of the curve; arcs in
    an unbounded band go to infinity.  The arcs of a band are joined through P when interval arithmetic proves that
    no removed factor vanishes at P, and are left apart otherwise, which can only split a component.  A bounded band
    that no arc enters can hold only an isolated point of the curve, which is a singular point.  Unless interval
    arithmetic proves h nonzero there, the real singular points (h = h_x = h_y = 0, solved exactly in shape position)
    are searched for one over c in the band; it is a component if no removed factor vanishes at it.
    """

    def __init__(self, piece):
        self.piece = piece
        h = piece.rem[0]
        a, b = piece.free
        if not {a, b} <= h.free_symbols:
            raise ValueError("not a curve in both variables")
        if len(sympy.factor_list(h)[1]) != 1 or sympy.factor_list(h)[1][0][1] != 1:
            raise ValueError("the curve is reducible")
        self.x, self.y = (a, b) if sympy.Poly(h, b).degree() <= sympy.Poly(h, a).degree() else (b, a)
        self.h = h
        P = sympy.Poly(h, self.y)
        self.lc = sympy.expand(P.LC())
        self.disc = sympy.expand(sympy.discriminant(P).as_expr())
        self._singular = None

    def singular_points(self):
        """The real points where h, h_x and h_y vanish, as (z, x(z), y(z), q(z)) with z a RealRoot of q."""
        if self._singular is None:
            x, y = self.x, self.y
            G = list(sympy.groebner([self.h, sympy.diff(self.h, x), sympy.diff(self.h, y)], x, y, order="lex"))
            pts = []
            if G != [1]:
                par = parametrize_ideal(G, [x, y])
                if par is None:
                    raise Undecided("singular points not in shape position")
                for qz, (cx, cy) in par:
                    for z in real_roots(qz.as_expr().subs(Z, X)):
                        pts.append((z, cx, cy, qz))
            self._singular = pts
        return self._singular

    def sign_at_point(self, e, point):
        """Sign of the polynomial e at a point from singular_points."""
        z, cx, cy, qz = point
        v = sympy.Poly(sympy.expand(e.subs({self.x: cx, self.y: cy}, simultaneous=True)), Z, domain="QQ").rem(qz)
        return z.sign(v.as_expr().subs(Z, X))

    def isolated_point(self, c, below, above):
        """The real singular point over x = c with below < y < above, or None."""
        for point in self.singular_points():
            z, cx, cy, qz = point
            if c.lo == c.hi:
                on_fibre = self.sign_at_point(self.x - c.lo, point) == 0
            else:
                m = c.m.as_expr().subs(X, self.x)
                on_fibre = (self.sign_at_point(m, point) == 0 and self.sign_at_point(self.x - c.lo, point) > 0
                            and self.sign_at_point(self.x - c.hi, point) < 0)
            if on_fibre and self.sign_at_point(self.y - below, point) > 0 and self.sign_at_point(self.y - above, point) < 0:
                return point
        return None

    def point_chirotope(self, point, removed):
        """Normalized chirotope at a point of the curve, or None if a removed factor vanishes there."""
        if any(self.sign_at_point(g, point) == 0 for g in removed):
            return None
        sp = self.piece.space
        raw = {}
        for t, (num, den) in self.piece.brs.items():
            raw[t] = 0 if t in sp.nb else self.sign_at_point(num, point) * self.sign_at_point(den, point)
        if any(raw[t] == 0 for t in raw if t not in sp.nb):
            raise RuntimeError("a basis bracket vanishes at a point where no removed factor does")
        return sp.normalized(raw)

    def ux(self, e):
        return sympy.expand(e.subs(self.x, X))

    def roots_at(self, xs):
        """The real roots in y of h(xs, y) for a rational xs, in increasing order."""
        return real_roots(sympy.expand(self.h.subs(self.x, xs)).subs(self.y, X))

    def sign_at(self, e, xs, ry):
        """Sign of the polynomial e at (xs, ry) for a rational xs and a RealRoot ry."""
        v = sympy.expand(e.subs(self.x, xs))
        if self.y not in v.free_symbols:
            return sign_rational(v, {})
        return ry.sign(v.subs(self.y, X))

    def chirotope(self, xs, ry):
        sp = self.piece.space
        raw = {}
        for t, (num, den) in self.piece.brs.items():
            raw[t] = 0 if t in sp.nb else self.sign_at(num, xs, ry) * self.sign_at(den, xs, ry)
        if any(raw[t] == 0 for t in raw if t not in sp.nb):
            raise RuntimeError("arc sample is not a realization")
        return sp.normalized(raw)

    def bands(self, ys, seps, xs):
        """The band of each real root of h(xs, y): the number of separators below it."""
        out = []
        for r in self.roots_at(xs):
            out.append(sum(1 for s in seps if r.sign(X - s) > 0))
        return out

    def neighbourhood(self, c, prev, nxt, seps):
        """Rationals xl < c < xr inside the strips next to c with h(x, s) != 0 for every separator s and x in
        [xl, xr], proved by exact root counting."""
        cc = RealRoot(c.m, c.lo, c.hi)
        xl = xr = None
        for _ in range(80):
            if cc.lo < cc.hi:
                xl, xr = cc.lo, cc.hi
            else:
                v = cc.lo
                xl = (xl + v) / 2 if xl is not None and xl < v else ((prev.hi + v) / 2 if prev else v - 1)
                xr = (xr + v) / 2 if xr is not None and xr > v else ((v + nxt.lo) / 2 if nxt else v + 1)
            if all(sympy.Poly(sympy.expand(self.h.subs(self.y, sympy.Rational(s.numerator, s.denominator))),
                              self.x).count_roots(sympy.Rational(xl.numerator, xl.denominator),
                                                  sympy.Rational(xr.numerator, xr.denominator)) == 0
                   for s in seps):
                return xl, xr
            if cc.lo < cc.hi:
                cc.refine()
        raise Undecided("separators not proved free of the curve")

    def components(self):
        x, y = self.x, self.y
        removed = sorted(self.piece.removed, key=str)
        polys = [self.ux(self.lc), self.ux(self.disc)]
        for g in removed:
            polys.append(self.ux(sympy.resultant(self.h, g, y)) if y in g.free_symbols else self.ux(g))
        crit = real_roots(*[q for q in polys if not sympy.sympify(q).is_number])
        cuts = [None] + crit + [None]
        samples = []
        for left, right in zip(cuts, cuts[1:]):
            lo = None if left is None else left.hi
            hi = None if right is None else right.lo
            if lo is None and hi is None:
                v = Fraction(0)
            elif lo is None:
                v = hi - 1
            elif hi is None:
                v = lo + 1
            else:
                v = rational_between(lo, hi)
            samples.append(v)
        parent, chis, counts, isolated = {}, {}, [], []
        for i, xs in enumerate(samples):
            rs = self.roots_at(xs)
            counts.append(len(rs))
            for k, r in enumerate(rs):
                parent[(i, k)] = (i, k)
                chis[(i, k)] = self.chirotope(xs, r)

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        for j, c in enumerate(crit):
            m = c.m.as_expr().subs(X, x)
            N = sympy.expand(sympy.resultant(m, self.h, x))
            ys = real_roots(N.subs(y, X)) if y in N.free_symbols else []
            seps = []
            if ys:
                seps = [ys[0].lo - 1] + [(r1.hi + r2.lo) / 2 for r1, r2 in zip(ys, ys[1:])] + [ys[-1].hi + 1]
            prev = crit[j - 1] if j > 0 else None
            nxt = crit[j + 1] if j + 1 < len(crit) else None
            xl, xr = self.neighbourhood(c, prev, nxt, seps) if seps else (None, None)
            if not seps:
                continue
            incident = {}
            for strip, xs in ((j, xl), (j + 1, xr)):
                bs = self.bands(ys, seps, xs)
                if len(bs) != counts[strip]:
                    raise RuntimeError("the number of arcs changed inside a strip")
                for k, band in enumerate(bs):
                    incident.setdefault(band, []).append((strip, k))
            for band in range(1, len(seps)):
                ry = ys[band - 1]
                if band not in incident:
                    if not box_nonzero(self.h, x, y, RealRoot(c.m, c.lo, c.hi), RealRoot(ry.m, ry.lo, ry.hi)):
                        point = self.isolated_point(c, seps[band - 1], seps[band])
                        if point is not None:
                            chi = self.point_chirotope(point, removed)
                            if chi is not None:
                                isolated.append(chi)
                    continue
                if all(box_nonzero(g, x, y, RealRoot(c.m, c.lo, c.hi), RealRoot(ry.m, ry.lo, ry.hi)) for g in removed):
                    nodes = incident[band]
                    for n in nodes[1:]:
                        parent[find(n)] = find(nodes[0])
        comps = {}
        for node in parent:
            comps.setdefault(find(node), set()).add(chis[node])
        if any(len(v) != 1 for v in comps.values()):
            raise RuntimeError("a component carries two chirotopes")
        return [next(iter(v)) for v in comps.values()] + isolated
