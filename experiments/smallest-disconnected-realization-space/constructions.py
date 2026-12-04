"""Constructible rank-3 configurations and a certificate that their realization spaces are disconnected.

A construction starts from the frame e1, e2, e3, e1 + e2 + e3 and adds points one at a time:
  ("line", a, b)        a free point a + T b on the line through points a and b (T a new parameter),
  ("plane",)            a free point (T, U, 1) (two new parameters),
  ("meet", a, b, c, d)  the intersection (a x b) x (c x d) of the lines ab and cd.
Every vector is a polynomial in the parameters with integer coefficients, divided by the gcd of its coordinates.

For a chirotope chi of the construction (the signs at a parameter value where no bracket vanishes that does not
vanish identically), every realization of chi is linearly equivalent, up to positive column scalings and a choice
of signs of the columns, to the construction at exactly one parameter value: the frame fixes the linear map, a point
on a line ab other than b is a + T b for one T, and a point on two distinct lines is their intersection.  So the
realization space modulo GL(3, R) is homeomorphic to the set P(chi) of parameter values whose configuration has
chirotope chi up to reorientation, times one positive scalar for every vector but the fourth (README.md).  If a
polynomial f divides a bracket that chi does not make zero, f has no zero on P(chi); two values in P(chi) at which
f has opposite signs lie in different connected components.
"""
import itertools

import flint

FRAME = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def det(u, v, w):
    return u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0]) + u[2] * (v[0] * w[1] - v[1] * w[0])


def is_zero_vector(v):
    return all(c == 0 for c in v)


def reduce_vector(v):
    """Divide the coordinates by their polynomial gcd (keeping integer content positive)."""
    g = v[0].gcd(v[1]).gcd(v[2])
    if g == 0 or g.is_constant():
        return v
    return tuple(c // g for c in v)


def parameter_count(steps):
    return sum(1 if s[0] == "line" else 2 if s[0] == "plane" else 0 for s in steps)


class Builder:
    """A construction in progress with room for `params` parameters."""

    def __init__(self, params):
        names = tuple("p%d" % i for i in range(max(params, 1)))
        self.ctx = flint.fmpz_mpoly_ctx.get(names, "lex")
        self.gens = self.ctx.gens()
        one = self.ctx.from_dict({(0,) * len(names): 1})
        self.one = one
        self.vecs = [tuple(one * c for c in f) for f in FRAME]
        self.steps = []
        self.used = 0

    def candidate(self, s):
        if s[0] == "line":
            a, b = self.vecs[s[1]], self.vecs[s[2]]
            t = self.gens[self.used]
            v = tuple(a[i] + t * b[i] for i in range(3))
        elif s[0] == "plane":
            v = (self.gens[self.used], self.gens[self.used + 1], self.one)
        else:
            a, b, c, d = (self.vecs[i] for i in s[1:])
            v = cross(cross(a, b), cross(c, d))
        if is_zero_vector(v):
            return None
        v = reduce_vector(v)
        if any(is_zero_vector(cross(v, w)) for w in self.vecs):
            return None
        return v

    def add(self, s, max_degree=None):
        """Append step s and return True, or return False and change nothing if it is degenerate."""
        v = self.candidate(s)
        if v is None or (max_degree is not None and max(c.total_degree() for c in v) > max_degree):
            return False
        self.vecs.append(v)
        self.steps.append(tuple(s))
        self.used += {"line": 1, "plane": 2}.get(s[0], 0)
        return True


def build(steps):
    """Return (ctx, vectors) or None if a step is degenerate (a zero vector or a repeated point)."""
    b = Builder(parameter_count(steps))
    for s in steps:
        if not b.add(s):
            return None
    return b.ctx, b.vecs


def brackets(vecs):
    """All brackets det(x_i, x_j, x_k), i < j < k, as polynomials."""
    return {ijk: det(*(vecs[i] for i in ijk)) for ijk in itertools.combinations(range(len(vecs)), 3)}
