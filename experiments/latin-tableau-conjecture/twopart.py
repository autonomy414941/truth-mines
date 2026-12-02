"""Two part sizes lambda = (a^p, b^q): count conditions, the count flow, and the
explicit construction of a Latin tableau of any feasible type.

Rectangles: X = P x B (p x b), Y = P x A (p x (a-b)), Z = Q x B (q x b), where
P = long rows, Q = short rows, B = first b columns, A = last a-b columns.
Per colour of size m: (x, y, z) >= 0, x+y+z = m, x+y <= p, z <= q, x+z <= b,
y <= a-b.  Equivalently y in [(m-b)^+, a-b], z in [(m-p)^+, q], y+z <= m."""
from common import two_part, feasible_flow


def pos(v):
    return v if v > 0 else 0


def conditions(a, b, p, q, mu):
    """The conditions that the Hoffman cut analysis produces (README.md, Lemma 4).
    Returns dict name -> bool."""
    Y, Z, X = p * (a - b), q * b, p * b
    d1 = min(a, p + q, p + b)
    return {
        'C0 per-colour  mu_1 <= min(a,p+q,p+b)': max(mu) <= d1,
        'C1 sum (m-b)^+ <= p(a-b)': sum(pos(m - b) for m in mu) <= Y,
        'C2 sum (m-p)^+ <= qb': sum(pos(m - p) for m in mu) <= Z,
        'C3 sum min(m,p,a-b) >= p(a-b)': sum(min(m, p, a - b) for m in mu) >= Y,
        'C4 sum min(m,q,b) >= qb': sum(min(m, q, b) for m in mu) >= Z,
        'C5 sum (m-(a-b)-q)^+ <= pb': sum(pos(m - (a - b) - q) for m in mu) <= X,
    }


def count_flow(a, b, p, q, mu):
    """Integral per-colour counts (x_c, y_c, z_c) via a flow with bounds, or None."""
    if max(mu) > min(a, p + q, p + b):
        return None
    s, t, eta, zeta = 0, 1, 2, 3
    arcs = []
    for c, m in enumerate(mu):
        v = 4 + c
        arcs.append((s, v, 0, m))
        arcs.append((v, eta, pos(m - b), a - b))
        arcs.append((v, zeta, pos(m - p), q))
    arcs.append((eta, t, p * (a - b), p * (a - b)))
    arcs.append((zeta, t, q * b, q * b))
    f = feasible_flow(4 + len(mu), arcs, s, t)
    if f is None:
        return None
    out = []
    for c, m in enumerate(mu):
        y, z = f[3 * c + 1], f[3 * c + 2]
        out.append((m - y - z, y, z))
    return out


def build(a, b, p, q, mu):
    """Latin tableau of shape (a^p, b^q) and type mu, or None if the counts
    are infeasible.  Uses blocklemma.build_from_counts."""
    from blocklemma import build_from_counts
    xyz = count_flow(a, b, p, q, mu)
    if xyz is None:
        return None
    row_blocks = [list(range(p)), list(range(p, p + q))]
    col_blocks = [list(range(b)), list(range(b, a))]
    rects = [(0, 0), (0, 1), (1, 0)]          # X, Y, Z
    n = {c: {(0, 0): x, (0, 1): y, (1, 0): z} for c, (x, y, z) in enumerate(xyz)}
    return build_from_counts(row_blocks, col_blocks, rects, n)
