"""Floating point value of the full relaxation behind the bounds. Not part of the proof.

The unknowns are all integrals of x^alpha d^beta u d^gamma u with |alpha| <= 2 and derivatives of
order at most 2. The constraints are the integration by parts identities, the equation tested
with P u for the monomials P of degree at most 2, the centre of mass, and the positivity of the
Gram matrix of the functions x^alpha d^beta u with |alpha| <= 1. The value is the largest value
that these constraints allow for the quotient of the proof, divided by lambda_1: the sum over i of
the numerators of the Rayleigh quotients of the functions x_i u, over the sum of the denominators.
The proof uses a small part of these constraints; this script measures whether the rest would
give more.

usage: python3 level_one_relaxation.py KIND DIMENSION     (needs numpy, scipy and clarabel)
"""
import sys

import numpy as np

import ball_check
import ratio_bounds as rb


def monomials(n, degree):
    out = [(0,) * n]
    for d in range(1, degree + 1):
        def rec(prefix, left, slots):
            if slots == 1:
                yield prefix + (left,)
                return
            for a in range(left, -1, -1):
                yield from rec(prefix + (a,), left - a, slots - 1)
        out += list(rec((), d, n))
    return out


def poly_derivative(p, k):
    out = {}
    for mono, c in p.items():
        if mono[k]:
            m = mono[:k] + (mono[k] - 1,) + mono[k + 1:]
            out[m] = out.get(m, 0) + c * mono[k]
    return out


def poly_product(p, q):
    out = {}
    for a, c in p.items():
        for b, d in q.items():
            m = tuple(x + y for x, y in zip(a, b))
            out[m] = out.get(m, 0) + c * d
    return out


def raised(order, k):
    return order[:k] + (order[k] + 1,) + order[k + 1:]


def moment_key(mono, order1, order2):
    return (mono, order1, order2) if order1 <= order2 else (mono, order2, order1)


# A function is {derivative order of u: polynomial}, meaning the sum of polynomial * d^order u.
def integral_of_product(f, g, coefficient=1, out=None):
    """The integral of f g as a linear form in the moments."""
    out = {} if out is None else out
    for order1, p in f.items():
        for order2, q in g.items():
            for mono, c in poly_product(p, q).items():
                k = moment_key(mono, order1, order2)
                out[k] = out.get(k, 0) + coefficient * c
    return out


def derivative(f, k):
    out = {}
    for order, p in f.items():
        dp = poly_derivative(p, k)
        if dp:
            cur = out.setdefault(order, {})
            for m, c in dp.items():
                cur[m] = cur.get(m, 0) + c
        cur = out.setdefault(raised(order, k), {})
        for m, c in p.items():
            cur[m] = cur.get(m, 0) + c
    return out


def laplacian(f, n):
    out = {}
    for k in range(n):
        for order, p in derivative(derivative(f, k), k).items():
            cur = out.setdefault(order, {})
            for m, c in p.items():
                cur[m] = cur.get(m, 0) + c
    return out


def dirichlet(f, g, n, coefficient=1, out=None):
    out = {} if out is None else out
    for k in range(n):
        integral_of_product(derivative(f, k), derivative(g, k), coefficient, out)
    return out


def build(kind, n):
    """The linear forms of the relaxation in dimension n."""
    zero = (0,) * n
    unit = [tuple(1 if j == i else 0 for j in range(n)) for i in range(n)]
    second = sorted({tuple(a + b for a, b in zip(unit[i], unit[j])) for i in range(n) for j in range(i, n)})
    orders, low = [zero] + unit + second, [zero] + unit
    eigenvalue = ball_check.first_eigenvalue(kind, n)
    u, one = {zero: {zero: 1.0}}, {zero: 1.0}
    weights = monomials(n, 2)
    keys = sorted({moment_key(m, o1, o2) for m in weights for i, o1 in enumerate(orders) for o2 in orders[i:]})
    index = {k: i for i, k in enumerate(keys)}
    form_b = (lambda f, g, c=1, out=None: dirichlet(f, g, n, c, out)) if kind == 'buckling' else integral_of_product
    equalities = []
    for m in weights:
        P = {m: 1.0}
        for i, o1 in enumerate(low):
            for o2 in low[i:]:
                for k in range(n):
                    # the integral of d_k (P d^o1 u d^o2 u) vanishes
                    row = integral_of_product(derivative({o1: P}, k), {o2: one})
                    integral_of_product({o1: P}, derivative({o2: one}, k), 1, row)
                    equalities.append(row)
        for o in low:
            for i in range(n):
                for j in range(i + 1, n):
                    for k in range(n):
                        # the integral of d_i (P d^o u d_j d_k u) - d_j (P d^o u d_i d_k u) vanishes
                        row = {}
                        di, dj = poly_derivative(P, i), poly_derivative(P, j)
                        if di:
                            integral_of_product({o: di}, {raised(unit[j], k): one}, 1, row)
                        integral_of_product({raised(o, i): P}, {raised(unit[j], k): one}, 1, row)
                        if dj:
                            integral_of_product({o: dj}, {raised(unit[i], k): one}, -1, row)
                        integral_of_product({raised(o, j): P}, {raised(unit[i], k): one}, -1, row)
                        equalities.append(row)
        Pu = {zero: P}
        row = integral_of_product(laplacian(u, n), laplacian(Pu, n))
        form_b(u, Pu, -eigenvalue, row)
        equalities.append(row)
    trial = [{zero: {unit[i]: 1.0}} for i in range(n)]
    equalities += [form_b(x, u) for x in trial]
    norm, objective = {}, {}
    for x in trial:
        form_b(x, x, 1, norm)
        integral_of_product(laplacian(x, n), laplacian(x, n), 1 / eigenvalue, objective)

    def vector(row):
        v = np.zeros(len(keys))
        for k, c in row.items():
            v[index[k]] += c
        return v
    gram = [(m, o) for m in monomials(n, 1) for o in orders
            if not (kind == 'buckling' and sum(m) == 1 and o == zero)]
    return {'index': index, 'equalities': np.array([vector(r) for r in equalities]),
            'norm': vector(norm), 'objective': vector(objective), 'gram': gram}


def value(kind, n):
    """(value of the relaxation, solver status, least eigenvalue of the Gram matrix at the optimum)."""
    import clarabel
    from scipy import sparse
    from scipy.linalg import qr
    system = build(kind, n)
    index, gram = system['index'], system['gram']
    E = system['equalities']
    E = E[np.abs(E).max(axis=1) > 0]
    E = E / np.abs(E).max(axis=1)[:, None]
    _, triangle, pivots = qr(E.T, mode='economic', pivoting=True)
    diagonal = np.abs(np.diag(triangle))
    rank = int(np.sum(diagonal > 1e-9 * diagonal[0]))
    size = len(gram)

    def entry(i, j):
        (m1, o1), (m2, o2) = gram[i], gram[j]
        return index[moment_key(tuple(a + b for a, b in zip(m1, m2)), o1, o2)]
    pairs = [(i, j) for j in range(size) for i in range(j + 1)]
    lower = sparse.csr_matrix(([1.0 if i == j else np.sqrt(2.0) for i, j in pairs],
                               (range(len(pairs)), [entry(i, j) for i, j in pairs])), shape=(len(pairs), len(index)))
    A = sparse.vstack([sparse.csr_matrix(E[pivots[:rank]]), sparse.csr_matrix(system['norm'][None, :]), -lower]).tocsc()
    b = np.concatenate([np.zeros(rank), [1.0], np.zeros(len(pairs))])
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_iter = 300
    settings.tol_gap_abs = settings.tol_gap_rel = settings.tol_feas = 1e-10
    solution = clarabel.DefaultSolver(sparse.csc_matrix((len(index), len(index))), -system['objective'], A, b,
                                      [clarabel.ZeroConeT(rank + 1), clarabel.PSDTriangleConeT(size)], settings).solve()
    x = np.array(solution.x)
    G = np.array([[x[entry(i, j)] for j in range(size)] for i in range(size)])
    return float(system['objective'] @ x), str(solution.status), float(np.linalg.eigvalsh(G).min())


def proved_bound(kind, n):
    if kind == 'buckling':
        return 1 + float(rb.buckling_excess_enclosure(n)[1])
    return float(rb.plate_bound(n, rb.plate_best_constant(n, 9)))


if __name__ == '__main__':
    kind, n = sys.argv[1], int(sys.argv[2])
    relaxation, status, least = value(kind, n)
    proved = proved_bound(kind, n)
    print('%s n=%d: relaxation %.9f | proved bound %.9f | difference %.1e | %s | least Gram eigenvalue %.1e' % (
        kind, n, relaxation, proved, relaxation - proved, status, least), flush=True)
