"""Certificates that a constructible configuration has a disconnected realization space.

Let U be the set of parameter values at which no bracket that is not identically zero vanishes.  Every irreducible
factor of such a bracket is nonzero, so of constant sign, on each connected component of U.  The realization space
of a chirotope chi is homeomorphic to the union of the components of U on which the normalized chirotope (below)
equals chi, times positive scalings (constructions.py).  So two parameter values with the same normalized chirotope
lie in different components of the realization space if
  (a) some factor has opposite signs at them, or
  (b) there is one parameter and some factor has a root between them.
A certificate is such a pair of rational parameter values; check() verifies it in exact arithmetic.

The normalized chirotope multiplies the sign of each element i >= 4 by the sign of a fixed bracket of i with two
frame elements.  Two configurations have the same normalized chirotope exactly when their chirotopes agree up to
reorientation, because the frame vectors never change.

Finders:
  kernel(a)          the changes of factor signs that leave the normalized chirotope unchanged (a GF(2) space);
                     certificates of kind (a) need it to be nonzero.
  crossing_pairs(a)  points on either side of a common real zero of the factors in a small kernel vector.
  sampled_pairs(a)   random rational points grouped by normalized chirotope.
  interval_pairs(a)  for one parameter, one exact point in every interval of U (interval_samples); this decides
                     connectedness.
"""
import itertools
from fractions import Fraction

import numpy as np
import sympy

from constructions import brackets, build


def evaluate_exact(poly, point):
    total = Fraction(0)
    for exps, coeff in zip(poly.monoms(), poly.coeffs()):
        term = Fraction(int(coeff))
        for x, e in zip(point, exps):
            if e:
                term *= x ** int(e)
        total += term
    return total


def sign(x):
    return (x > 0) - (x < 0)


class Evaluator:
    """Vectorized float evaluation of one polynomial at many points."""

    def __init__(self, poly):
        self.exps = np.array(list(poly.monoms()), dtype=np.int64).reshape(-1, len(poly.context().gens()))
        self.coeffs = np.array([float(int(c)) for c in poly.coeffs()])

    def __call__(self, points):
        return np.prod(points[:, None, :] ** self.exps[None, :, :], axis=2) @ self.coeffs


class Analysis:
    """Brackets of a construction, their irreducible factors, and the normalization of the chirotope."""

    def __init__(self, steps):
        built = build(steps)
        if built is None:
            raise ValueError("degenerate construction")
        self.steps = steps
        self.ctx, self.vecs = built
        self.n = len(self.vecs)
        self.k = sum(1 if s[0] == "line" else 2 if s[0] == "plane" else 0 for s in steps)
        br = brackets(self.vecs)
        self.zero = {t for t, p in br.items() if p == 0}
        self.triples = [t for t in br if t not in self.zero]
        self.refs = []
        for i in range(4, self.n):
            self.refs.append(next(tuple(sorted((i, j, k))) for j, k in itertools.combinations(range(4), 2)
                                  if tuple(sorted((i, j, k))) not in self.zero))
        self.factors = {}
        self.structure = {}
        for t in self.triples:
            const, found = br[t].factor()
            entries = []
            for f, m in found:
                if str(-f) in self.factors:
                    f, const = -f, const * (-1) ** m
                self.factors.setdefault(str(f), f)
                entries.append((str(f), int(m)))
            self.structure[t] = (sign(int(const)), entries)
        self.keys = sorted(self.factors)
        self.index = {key: j for j, key in enumerate(self.keys)}
        self.eval = [Evaluator(self.factors[key]) for key in self.keys]
        self.grad = [[Evaluator(self.factors[key].derivative(v)) for v in range(self.k)] for key in self.keys]

    def chirotope_from_factor_signs(self, fs):
        """Normalized chirotopes (rows) from factor sign rows fs (entries +-1)."""
        raw = {}
        for t in self.triples:
            const, entries = self.structure[t]
            s = np.full(len(fs), const, dtype=np.int8)
            for key, m in entries:
                if m % 2:
                    s = s * fs[:, self.index[key]]
            raw[t] = s
        flip = [np.ones(len(fs), dtype=np.int8)] * 4 + [raw[r] for r in self.refs]
        return np.stack([raw[t] * flip[t[0]] * flip[t[1]] * flip[t[2]] for t in self.triples], axis=1)

    def factor_values(self, points):
        return np.stack([ev(points) for ev in self.eval], axis=1)


def exact_chirotope(a, point):
    vecs = [tuple(evaluate_exact(c, point) for c in v) for v in a.vecs]

    def det(t):
        u, v, w = (vecs[i] for i in t)
        return (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
                + u[2] * (v[0] * w[1] - v[1] * w[0]))

    raw = {t: sign(det(t)) for t in itertools.combinations(range(a.n), 3)}
    flip = [1] * 4 + [raw[r] for r in a.refs]
    return {t: s * flip[t[0]] * flip[t[1]] * flip[t[2]] for t, s in raw.items()}


def check(a, p1, p2):
    """Verify a certificate in exact arithmetic; return the reasons it holds (an empty list if it does not)."""
    c1, c2 = exact_chirotope(a, p1), exact_chirotope(a, p2)
    if c1 != c2 or {t for t, s in c1.items() if s == 0} != a.zero:
        return []
    reasons = [("opposite signs", key) for key in a.keys
               if sign(evaluate_exact(a.factors[key], p1)) != sign(evaluate_exact(a.factors[key], p2))]
    if a.k == 1:
        x = sympy.Symbol("x")
        lo, hi = sorted((p1[0], p2[0]))
        for key in a.keys:
            poly = sympy.Poly(str(a.factors[key]).replace("p0", "x"), x)
            if poly.count_roots(sympy.Rational(lo.numerator, lo.denominator),
                                sympy.Rational(hi.numerator, hi.denominator)) > 0:
                reasons.append(("root between", key))
    return reasons


def _gf2_nullspace(rows, ncols):
    rows = [r for r in rows if r]
    rref, pivots = [], []
    for col in range(ncols):
        bit = 1 << col
        idx = next((i for i, r in enumerate(rows) if r & bit), None)
        if idx is None:
            continue
        pr = rows.pop(idx)
        rows = [r ^ pr if r & bit else r for r in rows]
        rref = [r ^ pr if r & bit else r for r in rref]
        rref.append(pr)
        pivots.append(col)
    pivot_set = set(pivots)
    basis = []
    for free in range(ncols):
        if free in pivot_set:
            continue
        v = 1 << free
        for pc, pr in zip(pivots, rref):
            if pr >> free & 1:
                v |= 1 << pc
        basis.append(v)
    return basis


def _gf2_span_basis(vectors):
    basis = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return basis


def kernel(a):
    """A basis (bitmasks over a.keys) of the factor sign changes that leave the normalized chirotope unchanged."""
    nf = len(a.keys)
    rows = []
    for t in a.triples:
        r = 0
        for key, m in a.structure[t][1]:
            if m % 2:
                r |= 1 << a.index[key]
        for i in t:
            if i >= 4:
                r |= 1 << (nf + i - 4)
        rows.append(r)
    mask = (1 << nf) - 1
    return _gf2_span_basis([v & mask for v in _gf2_nullspace(rows, nf + a.n - 4)])


def small_kernel_vectors(basis, max_support, limit=4096):
    """Nonzero kernel vectors with at most max_support factors, smallest support first."""
    out = set()
    for r in range(1, len(basis) + 1):
        for combo in itertools.combinations(basis, r):
            v = 0
            for b in combo:
                v ^= b
            if 0 < bin(v).count("1") <= max_support:
                out.add(v)
            if len(out) >= limit:
                break
    return sorted(out, key=lambda v: (bin(v).count("1"), v))


def _rational(x, denominator):
    return [Fraction(round(v * denominator), denominator) for v in x]


def crossing_pairs(a, rng, max_support=None, starts=30, delta=1e-4, denominator=10 ** 8):
    """For each small kernel vector, look for a real point where exactly its factors vanish, transversally, and
    return the two rational points beside it at which all those factors are positive, respectively negative."""
    found = []
    support_cap = a.k if max_support is None else max_support
    for v in small_kernel_vectors(kernel(a), support_cap):
        idx = [j for j in range(len(a.keys)) if v >> j & 1]
        for _ in range(starts):
            x = rng.uniform(-3, 3, size=a.k)
            for _ in range(80):
                F = np.array([a.eval[j](x[None, :])[0] for j in idx])
                J = np.array([[a.grad[j][i](x[None, :])[0] for i in range(a.k)] for j in idx])
                if not (np.isfinite(F).all() and np.isfinite(J).all()) or np.abs(x).max() > 1e4:
                    break
                step = np.linalg.lstsq(J, -F, rcond=None)[0]
                x = x + step
                if np.abs(step).max() < 1e-14 * (1 + np.abs(x).max()):
                    break
            F = np.array([a.eval[j](x[None, :])[0] for j in idx])
            J = np.array([[a.grad[j][i](x[None, :])[0] for i in range(a.k)] for j in idx])
            if not np.isfinite(J).all() or np.abs(F).max() > 1e-9 or np.linalg.svd(J, compute_uv=False)[-1] < 1e-6:
                continue
            others = a.factor_values(x[None, :])[0]
            others[idx] = np.inf
            if np.abs(others).min() < 1e-5:
                continue
            d = np.linalg.lstsq(J, np.ones(len(idx)), rcond=None)[0]
            d *= delta / np.abs(d).max()
            p1, p2 = _rational(x + d, denominator), _rational(x - d, denominator)
            reasons = check(a, p1, p2)
            if reasons:
                found.append((p1, p2, reasons))
                break
    return found


def sampled_pairs(a, rng, count=20000, scales=(1, 3, 10), denominator=997):
    num = np.concatenate([rng.integers(-s * denominator, s * denominator + 1, size=(count // len(scales), a.k))
                          for s in scales])
    vals = a.factor_values(num / denominator)
    ok = (np.abs(vals) > 1e-9 * (1 + np.abs(vals).max(axis=0))).all(axis=1)
    num, vals = num[ok], vals[ok]
    fs = np.sign(vals).astype(np.int8)
    chis = a.chirotope_from_factor_signs(fs)
    groups = {}
    for i in range(len(num)):
        groups.setdefault(chis[i].tobytes(), {}).setdefault(fs[i].tobytes(), i)
    found = []
    for by_signs in groups.values():
        if len(by_signs) > 1:
            i, j = list(by_signs.values())[:2]
            p1 = [Fraction(int(x), denominator) for x in num[i]]
            p2 = [Fraction(int(x), denominator) for x in num[j]]
            reasons = check(a, p1, p2)
            if reasons:
                found.append((p1, p2, reasons))
    return found


def interval_samples(a):
    """One parameter: one rational point in every interval of U, from left to right."""
    x = sympy.Symbol("x")
    polys = [sympy.Poly(str(a.factors[key]).replace("p0", "x"), x) for key in a.keys
             if a.factors[key].total_degree() > 0]
    # Each root gets a closed isolating interval [lo, hi] and the index of its factor (distinct irreducible factors
    # have no common root). Neighbouring intervals may touch, for instance [0, 0] and [0, 1], so they are refined
    # until a gap separates every two of them; the midpoint of a gap is then not a root.
    roots = [[lo, hi, next(iter(owners))] for (lo, hi), owners in sympy.intervals(polys)] if polys else []
    while True:
        roots.sort(key=lambda r: (r[0], r[1]))
        touching = [r for left, right in zip(roots, roots[1:]) if left[1] >= right[0] for r in (left, right)]
        if not touching:
            break
        for r in touching:
            if r[0] != r[1]:
                r[0], r[1] = polys[r[2]].refine_root(r[0], r[1], eps=(r[1] - r[0]) / 4)
    bounds = [(Fraction(int(sympy.fraction(lo)[0]), int(sympy.fraction(lo)[1])),
               Fraction(int(sympy.fraction(hi)[0]), int(sympy.fraction(hi)[1]))) for lo, hi, _ in roots]
    samples = []
    if not bounds:
        samples.append(Fraction(0))
    else:
        samples.append(bounds[0][0] - 1)
        for (_, hi), (lo, _) in zip(bounds, bounds[1:]):
            samples.append((hi + lo) / 2)
        samples.append(bounds[-1][1] + 1)
    return samples


def interval_pairs(a):
    """One parameter: the pairs of intervals of U with equal chirotopes, as certificates of kind (b)."""
    seen = {}
    found = []
    for s in interval_samples(a):
        c = exact_chirotope(a, [s])
        if any(c[t] == 0 for t in a.triples):
            raise RuntimeError("a sample point %s between isolating intervals is a root" % s)
        key = tuple(sorted(c.items()))
        if key in seen:
            reasons = check(a, [seen[key]], [s])
            if reasons:
                found.append(([seen[key]], [s], reasons))
        else:
            seen[key] = s
    return found
