"""The relaxed system behind the bounds on lambda_2/lambda_1 for the buckling problem
(Delta^2 u = -lambda Delta u) and the clamped plate (Delta^2 u = lambda u) on a bounded open set
Omega of the plane, with u in H^2_0(Omega).

Write a(f, g) = int Delta f Delta g and b(f, g) = int grad f . grad g (buckling) or int f g
(plate).  Let u be a first eigenfunction: a(u, f) = lambda_1 b(u, f) for all f of H^2_0.  After a
scaling, a translation and a rotation of Omega:

    lambda_1 = lam1,   b(u, u) = 1,   b(x u, u) = b(y u, u) = b((x^2 - y^2) u, u) = 0.

The unknowns are the moments of u (moment_forms.py).  Put kappa = b(r^2 u, u), r^2 = x^2 + y^2.
What the system of a cell lo <= kappa <= hi states, each a consequence of the above and of
lambda_2 > t lambda_1 with t > 1:

  * the Gram matrix of the functions x^al d^be u, |al| <= gram_degree, is positive semidefinite
    (for the buckling problem the functions x^al u with |al| = gram_degree are left out: their
    squares enter no other condition);
  * the identities of moment_forms.kinematic_identities;
  * a(u, P u) = lam1 b(u, P u) for every monomial P of degree at most 2 gram_degree  (P u is in
    H^2_0 because u is, and u is an eigenfunction);
  * the normalisations above;
  * lo <= kappa <= hi (an end cell has only one of the two; a cell with both ends uses
    gram_degree 2, an end cell gram_degree 1);
  * Rayleigh-Ritz: a(w, w) >= lambda_2 b(w, w) >= t lam1 b(w, w) for every w of H^2_0 with
    b(w, u) = 0.  The functions x u, y u, (x^2 - y^2) u are such w.  In a cell with both ends,
    with centre k0 and half width h, so is  (r^2 - k0) u - d u  with d = kappa - k0, |d| <= h,
    and for it  a - t lam1 b  equals the value for (r^2 - k0) u plus (t - 1) lam1 d^2, which is at
    most that value plus (t - 1) lam1 h^2.  The matrix `ritz` is (a - t lam1 b)/lam1 on these
    functions with (t - 1) h^2 added to the last diagonal entry.
"""
from fractions import Fraction as Fr

from moment_forms import (CONSTANT, ONE, ORDERS, U, add_form, cleaned, dirichlet, inner,
                          kinematic_identities, key, lap, monomials, times)

KINDS = ('buckling', 'plate')
X, Y = {(1, 0): Fr(1)}, {(0, 1): Fr(1)}
X2_MINUS_Y2 = {(2, 0): Fr(1), (0, 2): Fr(-1)}
R2 = {(2, 0): Fr(1), (0, 2): Fr(1)}


def exact(value):
    """An integer or a Fraction as a Fraction; None stays None.  Anything else is refused, so that
    no floating point number enters the system."""
    if value is None:
        return None
    if isinstance(value, bool) or not isinstance(value, (int, Fr)):
        raise TypeError('an exact number is needed, got %r' % (value,))
    return Fr(value)


class Model:
    def __init__(self, kind, lam1, gram_degree):
        if kind not in KINDS or gram_degree not in (1, 2) or lam1 <= 0:
            raise ValueError('unknown model')
        self.kind, self.lam1, self.gram_degree = kind, exact(lam1), gram_degree
        self.degree = 2 * gram_degree
        b = self.b = dirichlet if kind == 'buckling' else inner
        self.vectors = [(mono, be) for mono in monomials(gram_degree) for be in ORDERS
                        if not (kind == 'buckling' and sum(mono) == gram_degree and be == (0, 0))]
        self.gram = [[{key((m1[0] + m2[0], m1[1] + m2[1]), b1, b2): Fr(1)} for m2, b2 in self.vectors]
                     for m1, b1 in self.vectors]
        self.keys = sorted({k for row in self.gram for form in row for k in form})
        self.eq = kinematic_identities(self.degree)
        for mono in monomials(self.degree):
            Pu = times({mono: Fr(1)})
            self.eq.append(cleaned(add_form(inner(lap(U), lap(Pu)), b(U, Pu), -self.lam1)))
        gauge = [X, Y] + ([X2_MINUS_Y2] if gram_degree == 2 else [])
        self.eq += [b(times(P), U) for P in gauge]
        self.eq.append(cleaned(add_form(b(U, U), {ONE: Fr(1)}, -1)))
        self.kappa = b(times(R2), U)
        polys = [X, Y] + ([X2_MINUS_Y2, R2, CONSTANT] if gram_degree == 2 else [])
        fs = [times(P) for P in polys]
        self.a_forms = [[inner(lap(f), lap(g)) for g in fs] for f in fs]
        self.b_forms = [[b(f, g) for g in fs] for f in fs]

    def ritz(self, t, lo, hi):
        """The Rayleigh-Ritz matrix of the cell, entries linear forms."""
        t, lo, hi = exact(t), exact(lo), exact(hi)
        two_ends = lo is not None and hi is not None
        if two_ends != (self.gram_degree == 2):
            raise ValueError('a cell with two ends uses gram_degree 2, an end cell gram_degree 1')
        if two_ends:
            k0 = (lo + hi) / 2
            rows = [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, -k0]]
        else:
            rows = [[1, 0], [0, 1]]
        n = len(rows)
        out = [[{} for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                for p, cp in enumerate(rows[i]):
                    for q, cq in enumerate(rows[j]):
                        if cp and cq:
                            add_form(out[i][j], self.a_forms[p][q], cp * cq / self.lam1)
                            add_form(out[i][j], self.b_forms[p][q], -cp * cq * t)
        if two_ends:
            h = (hi - lo) / 2
            add_form(out[n - 1][n - 1], {ONE: Fr(1)}, (t - 1) * h * h)
        return [[cleaned(f) for f in row] for row in out]

    def system(self, t, lo, hi):
        """(psd, eq, ineq) for the cell lo <= kappa <= hi; lo or hi may be None, not both."""
        t, lo, hi = exact(t), exact(lo), exact(hi)
        if lo is None and hi is None:
            raise ValueError('a cell needs an end')
        if lo is not None and hi is not None and not lo < hi:
            raise ValueError('an empty cell')
        ineq = {}
        if lo is not None:
            ineq['lower'] = cleaned(add_form(dict(self.kappa), {ONE: Fr(1)}, -lo))
        if hi is not None:
            ineq['upper'] = cleaned(add_form({ONE: hi}, self.kappa, -1))
        return [self.gram, self.ritz(t, lo, hi)], self.eq, ineq
