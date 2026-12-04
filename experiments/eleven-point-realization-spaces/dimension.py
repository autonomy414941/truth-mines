"""Witnesses that a realization space has real dimension at least 2.

After linear elimination a system of dimension d >= 2 is either an open subset of R^f (no equation left, f >= 2
free variables) or the zero set of one polynomial h in f >= 3 free variables.  A realization at rational values
of the free variables in the first case, or at a simple real root of h in one variable with the other free
variables rational in the second, has a neighbourhood of realizations of dimension f or f - 1 (implicit function
theorem; the conditions that no basis bracket and no denominator vanishes are open).  So the real realization
space has dimension at least 2 there.
"""
import random

import sympy

from curves import Piece, frac
from exact import X, real_roots

VALUES = [sympy.Rational(v) for v in ("1/2", "-1/2", "2", "-2", "3", "-3", "1/3", "-1/3", "5/2", "-5/2", "7", "-7")]


def points(count, tries):
    """tries tuples of count values, spread over all coordinates (fixed seed)."""
    rng = random.Random(count)
    for _ in range(tries):
        yield tuple(rng.choice(VALUES) for _ in range(count))


def nonbasis_vanish(piece, h):
    """True if every non-basis bracket vanishes on the zero set of h (its numerator is 0 or a multiple of h)."""
    for t in piece.space.nb:
        num = piece.brs[t][0]
        if num != 0 and (h is None or sympy.div(num, h, *piece.free)[1] != 0):
            return False
    return True


def witness(space, system, tries=60):
    """A point (as a dict of exact values or root descriptions) proving real dimension >= 2, or None."""
    piece = Piece(space, system)
    if piece.status != "ok":
        return None
    free, rem = piece.free, piece.rem
    # at the point every basis bracket and every denominator must be nonzero
    checks = [p for t, (num, den) in piece.brs.items() for p in ((den,) if t in space.nb else (num, den))]
    checks += piece.dens
    if not rem and len(free) >= 2:
        if not nonbasis_vanish(piece, None):
            return None
        for vals in points(len(free), tries):
            point = dict(zip(free, vals))
            if all(c.subs(point) != 0 for c in checks):
                return {"free": [str(v) for v in free], "values": [str(v) for v in vals]}
        return None
    if len(rem) == 1 and len(free) >= 3:
        h = rem[0]
        if not nonbasis_vanish(piece, h):
            return None
        for v in free:
            if sympy.Poly(h, v).degree() < 1:
                continue
            others = [u for u in free if u != v]
            for vals in points(len(others), tries):
                point = dict(zip(others, vals))
                hv = sympy.expand(h.subs(point))
                if hv.free_symbols != {v}:
                    continue
                dh = sympy.expand(sympy.diff(h, v).subs(point))
                for r in real_roots(hv.subs(v, X)):
                    if r.sign(dh.subs(v, X)) == 0:
                        continue
                    if all(r.sign(sympy.expand(c.subs(point)).subs(v, X)) != 0 for c in checks):
                        return {"free": [str(u) for u in others], "values": [str(x) for x in vals],
                                "root_of": str(hv), "variable": str(v), "interval": [str(r.lo), str(r.hi)]}
        return None
    return None
