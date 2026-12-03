"""Exact algebra of the moments of one function u of H^2_0(Omega), Omega a bounded open set of
the plane.

A moment is a number  int x^a y^b d^be u d^de u  over Omega, with be and de derivatives of order
at most 2.  Its key is ((a, b), be, de), with the pair be, de in the order that key() fixes.  A
linear form in the moments is a dict {key: Fraction}; the key ONE stands for the constant 1.

A function of the kind  sum_be Q_be(x, y) d^be u  with polynomials Q_be is stored as
{be: polynomial}, a polynomial as {(a, b): coefficient}.  inner(f, g) is the linear form
int f g.  The identities of kinematic_identities hold for every u of H^2_0(Omega): each is the
integral of a derivative of a function that vanishes outside a compact subset of Omega when u is
smooth with compact support, each term is continuous in the norm of H^2, and such u are dense.
"""
from fractions import Fraction as Fr

ORDERS = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))
LOW_ORDERS = ORDERS[:3]
ONE = 'one'
CONSTANT = {(0, 0): Fr(1)}
U = {(0, 0): CONSTANT}


def monomials(degree):
    return [(i, d - i) for d in range(degree + 1) for i in range(d, -1, -1)]


def pdiff(p, k):
    out = {}
    for (a, b), c in p.items():
        e = (a, b)[k]
        if e:
            m = (a - 1, b) if k == 0 else (a, b - 1)
            out[m] = out.get(m, 0) + c * e
    return out


def pmul(p, q):
    out = {}
    for (a, b), c in p.items():
        for (a2, b2), c2 in q.items():
            m = (a + a2, b + b2)
            out[m] = out.get(m, 0) + c * c2
    return {m: v for m, v in out.items() if v}


def padd(p, q, weight=1):
    out = dict(p)
    for m, v in q.items():
        out[m] = out.get(m, 0) + weight * v
    return {m: v for m, v in out.items() if v}


def raised(be, k):
    return (be[0] + 1, be[1]) if k == 0 else (be[0], be[1] + 1)


def times(P, f=U):
    """The function P f."""
    return {be: pmul(P, Q) for be, Q in f.items()}


def fadd(f, g, weight=1):
    out = dict(f)
    for be, Q in g.items():
        out[be] = padd(out.get(be, {}), Q, weight)
    return {be: Q for be, Q in out.items() if Q}


def grad(f, k):
    """The derivative of f in direction k (0 for x, 1 for y)."""
    out = {}
    for be, Q in f.items():
        dq = pdiff(Q, k)
        if dq:
            out[be] = padd(out.get(be, {}), dq)
        out[raised(be, k)] = padd(out.get(raised(be, k), {}), Q)
    return {be: Q for be, Q in out.items() if Q}


def lap(f):
    return fadd(grad(grad(f, 0), 0), grad(grad(f, 1), 1))


def key(mono, be, de):
    if (sum(be), be) > (sum(de), de):
        be, de = de, be
    return (mono, be, de)


def add_form(total, form, weight=1):
    for k, v in form.items():
        total[k] = total.get(k, 0) + weight * v
    return total


def cleaned(form):
    return {k: v for k, v in form.items() if v}


def inner(f, g):
    """The linear form int f g."""
    out = {}
    for be, Q in f.items():
        for de, R in g.items():
            for mono, c in pmul(Q, R).items():
                k = key(mono, be, de)
                out[k] = out.get(k, 0) + c
    return cleaned(out)


def dirichlet(f, g):
    """The linear form int grad f . grad g."""
    return cleaned(add_form(inner(grad(f, 0), grad(g, 0)), inner(grad(f, 1), grad(g, 1))))


def divergence_identity(P, be, de, k):
    """int d_k(P d^be u d^de u) = 0."""
    f, g = {be: P}, {de: CONSTANT}
    return cleaned(add_form(inner(grad(f, k), g), inner(f, grad(g, k))))


def null_identity(P, w, flipped):
    """int [d_x(P d^w u u_yy) - d_y(P d^w u u_xy)] = 0, or the same with x and y exchanged.
    The two terms with a third derivative cancel."""
    first, second, pure = ((1, 0, (2, 0)) if flipped else (0, 1, (0, 2)))
    row = divergence_identity(P, w, pure, first)
    return cleaned(add_form(row, divergence_identity(P, w, (1, 1), second), -1))


def kinematic_identities(degree):
    """Identities among the moments with weights of degree at most `degree`, in a fixed order.
    Two of them, for the weight 1, are the empty form: their terms cancel."""
    rows = []
    for mono in monomials(degree):
        P = {mono: Fr(1)}
        for i, be in enumerate(LOW_ORDERS):
            for de in LOW_ORDERS[i:]:
                for k in (0, 1):
                    rows.append(divergence_identity(P, be, de, k))
        for w in LOW_ORDERS:
            for flipped in (False, True):
                rows.append(null_identity(P, w, flipped))
    for r in rows:
        for mono, be, de in r:
            if sum(mono) > degree or sum(be) > 2 or sum(de) > 2:
                raise AssertionError('an identity leaves the set of moments')
    return rows
