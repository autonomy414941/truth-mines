"""Realization spaces of simple rank-3 matroids in frame coordinates.

A matroid is given by its non-bases and a frame: four elements, no three on a line.  The frame goes to e1, e2, e3
and e1 + e2 + e3.  The other elements are placed one at a time; each time the element on the most lines that
contain two placed elements is placed next, as the intersection of two of those lines, a point a + T b on the one
such line, or a point (T, U, 1) of the plane.  Every realization is, after a unique linear map of positive
determinant and a scaling of each vector, the construction at exactly one parameter value: the argument of the
12-point record (experiments/smallest-disconnected-realization-space) applies step by step.  Non-bases whose
brackets do not vanish identically become equations.  The real realization space of the matroid is therefore the
set of parameter values at which the equations hold and no basis bracket vanishes.

Every irreducible factor of a basis bracket is nonzero there, so these factors are removed from the equations.
Each equation then holds when one of its remaining irreducible factors vanishes, so the realization space is the
union over choices of one factor per equation of the sets ("systems") where the chosen factors vanish.
"""
import itertools
from dataclasses import dataclass

import flint
import sympy

FRAME = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]


def triples_colex(n):
    """3-subsets of range(n) in the order of the Corey-Luber data: by the largest element, then the next."""
    return sorted(itertools.combinations(range(n), 3), key=lambda t: (t[2], t[1], t[0]))


@dataclass(frozen=True)
class Matroid:
    n: int
    frame: tuple
    nonbases: frozenset

    @staticmethod
    def from_row(row):
        """Row of the Corey-Luber data: n frame marks, then '*' (basis) or '0' for each triple in colex order.  Rows
        without frame marks (their lists of all 3-lines matroids) get the first 4-set in lex order with no three
        elements on a line."""
        row = row.strip()
        framed = [n for n in range(4, 30) if len(row) == n + n * (n - 1) * (n - 2) // 6]
        if framed:
            n = framed[0]
            frame = tuple(i for i in range(n) if row[i] == "*")
            bits = row[n:]
        else:
            n = next(n for n in range(4, 30) if len(row) == n * (n - 1) * (n - 2) // 6)
            frame, bits = None, row
        nonbases = frozenset(t for t, c in zip(triples_colex(n), bits) if c == "0")
        if frame is None:
            frame = next(f for f in itertools.combinations(range(n), 4)
                         if not any(t in nonbases for t in itertools.combinations(f, 3)))
        return Matroid(n, frame, nonbases)

    def row(self):
        return ("".join("*" if i in self.frame else "0" for i in range(self.n))
                + "".join("0" if t in self.nonbases else "*" for t in triples_colex(self.n)))

    def lines(self):
        out = set()
        for i, j in itertools.combinations(range(self.n), 2):
            line = frozenset({i, j} | {k for k in range(self.n)
                                       if k not in (i, j) and tuple(sorted((i, j, k))) in self.nonbases})
            if len(line) >= 3:
                out.add(line)
        return sorted(out, key=sorted)


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def det(u, v, w):
    return u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0]) + u[2] * (v[0] * w[1] - v[1] * w[0])


def plan(m):
    """Construction order (element labels) and steps on positions in that order."""
    lines = m.lines()
    placed = list(m.frame)
    steps = []
    rest = [q for q in range(m.n) if q not in m.frame]
    while rest:
        def through(q):
            return [l for l in lines if q in l and len(l & set(placed)) >= 2]
        q = max(rest, key=lambda q: (len(through(q)), -q))
        pos = {lab: i for i, lab in enumerate(placed)}
        pairs = [tuple(sorted(pos[x] for x in sorted(l & set(placed))[:2])) for l in through(q)]
        steps.append(("meet",) + pairs[0] + pairs[1] if len(pairs) >= 2 else ("line",) + pairs[0] if pairs else ("plane",))
        placed.append(q)
        rest.remove(q)
    return placed, steps


def dimension(G, gens):
    """Krull dimension of the ideal with lex Groebner basis G: the size of a largest set of variables that contains
    the support of no leading monomial."""
    leads = [{i for i, e in enumerate(sympy.Poly(g, *gens).monoms()[0]) if e} for g in G]
    for size in range(len(gens), -1, -1):
        for S in itertools.combinations(range(len(gens)), size):
            if not any(lead <= set(S) for lead in leads):
                return size
    return 0


class Space:
    """The construction of a matroid, its brackets, and its equations."""

    def __init__(self, m):
        self.matroid = m
        self.order, self.steps = plan(m)
        self.k = sum({"line": 1, "plane": 2}.get(s[0], 0) for s in self.steps)
        names = tuple("p%d" % i for i in range(max(self.k, 1)))
        self.ctx = flint.fmpz_mpoly_ctx.get(names, "lex")
        gens = self.ctx.gens()
        one = self.ctx.from_dict({(0,) * len(names): 1})
        vecs = [tuple(one * c for c in f) for f in FRAME]
        used = 0
        self.status = "ok"
        for s in self.steps:
            if s[0] == "line":
                a, b = vecs[s[1]], vecs[s[2]]
                v = tuple(a[i] + gens[used] * b[i] for i in range(3))
                used += 1
            elif s[0] == "plane":
                v = (gens[used], gens[used + 1], one)
                used += 2
            else:
                v = cross(cross(vecs[s[1]], vecs[s[2]]), cross(vecs[s[3]], vecs[s[4]]))
                g = v[0].gcd(v[1]).gcd(v[2])
                if g != 0 and not g.is_constant():
                    v = tuple(c // g for c in v)
            if all(c == 0 for c in v):
                self.status = "zero vector"
            vecs.append(v)
        self.vecs = vecs
        pos = {lab: i for i, lab in enumerate(self.order)}
        self.nb = frozenset(tuple(sorted(pos[x] for x in t)) for t in m.nonbases)
        self.brackets = {t: det(*(vecs[i] for i in t)) for t in itertools.combinations(range(m.n), 3)}
        if self.status == "ok" and any(self.brackets[t] == 0 for t in self.brackets if t not in self.nb):
            self.status = "a basis bracket vanishes identically"
        self.nonzero = set()
        for t, p in self.brackets.items():
            if t not in self.nb and p != 0:
                for f, _ in p.factor()[1]:
                    self.nonzero.add(str(f))
                    self.nonzero.add(str(-f))
        self.equations = []
        for t in sorted(self.nb):
            p = self.brackets[t]
            if p == 0:
                continue
            fs = sorted({str(f) for f, _ in p.factor()[1] if str(f) not in self.nonzero})
            if not fs:
                self.status = "empty: an equation has only nonvanishing factors"
            self.equations.append(fs)
        self.gens = sympy.symbols("p0:%d" % max(self.k, 1))
        self.loc = {str(g): g for g in self.gens}
        # frame brackets used to normalize the chirotope (fixed by the matroid)
        self.refs = [next(tuple(sorted((i, j, k))) for j, k in itertools.combinations(range(4), 2)
                          if tuple(sorted((i, j, k))) not in self.nb) for i in range(4, m.n)]

    def sym(self, text):
        return sympy.sympify(str(text).replace("^", "**"), locals=self.loc)

    def systems(self):
        """Distinct choices of one factor per equation, each with its lex Groebner basis and dimension."""
        if self.status != "ok":
            return []
        choices = {tuple(sorted(set(c))) for c in itertools.product(*self.equations)}
        gens = self.gens[:self.k] if self.k else self.gens
        out = []
        for sysm in sorted(choices):
            polys = [self.sym(f) for f in sysm]
            if not polys:
                out.append({"factors": sysm, "groebner": [], "dim": self.k})
                continue
            G = list(sympy.groebner(polys, *gens, order="lex"))
            if G == [1]:
                continue
            dim = dimension(G, gens)
            out.append({"factors": sysm, "groebner": G, "dim": dim})
        return out

    def normalized(self, raw):
        """Normalized chirotope (tuple over sorted triples) from raw bracket signs."""
        flip = [1] * 4 + [raw[r] for r in self.refs]
        return tuple(raw[t] * flip[t[0]] * flip[t[1]] * flip[t[2]] for t in sorted(raw))
