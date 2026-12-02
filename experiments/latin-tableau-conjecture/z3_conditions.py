"""z3 cross-check of the inequalities in README.md (all a > b >= 1, p, q >= 1).
Each summed condition sum_c (delta_c - t)^+ <= C is equivalent to
alpha_k <= k t + C for all integers k >= 0 (README.md, Lemma 6).  Checked over
integers k >= 0 and, as a stronger statement, over real k >= 0."""
from z3 import Ints, Reals, Solver, If, And, Not, unsat, sat, ToReal


def zmin(*xs):
    m = xs[0]
    for x in xs[1:]:
        m = If(x < m, x, m)
    return m


def zpos(x):
    return If(x > 0, x, 0)


def run(real_k):
    a, b, p, q = Ints('a b p q')
    if real_k:
        (k,) = Reals('k')
        A, B, P, Q = ToReal(a), ToReal(b), ToReal(p), ToReal(q)
    else:
        (k,) = Ints('k')
        A, B, P, Q = a, b, p, q
    alpha = zmin(P * A + Q * B, P * (A - B) + k * B, k * A, k * P + Q * B, k * (P + B), k * (P + Q))
    conds = {
        'C1 alpha_k <= k b + p(a-b)': alpha <= k * B + P * (A - B),
        'C2 alpha_k <= k p + q b': alpha <= k * P + Q * B,
        'C3 alpha_k <= k min(p,a-b) + b(p+q)': alpha <= k * zmin(P, A - B) + B * (P + Q),
        'C4 alpha_k <= k min(q,b) + p a': alpha <= k * zmin(Q, B) + P * A,
        'C5 alpha_k <= k (a-b+q) + p b': alpha <= k * (A - B + Q) + P * B,
    }
    hyp = And(a > b, b >= 1, p >= 1, q >= 1, k >= 0)
    for name, c in conds.items():
        s = Solver()
        s.set('timeout', 120000)
        s.add(hyp, Not(c))
        r = s.check()
        print('%-5s %-40s %s' % ('real' if real_k else 'int', name,
                                 'proved' if r == unsat else ('COUNTEREXAMPLE %s' % s.model() if r == sat else 'unknown')))


def crude_bound():
    """Hand-proof bound for C5: Delta * (delta_1 - s)^+ <= p b, s = a-b+q."""
    a, b, p, q = Ints('a b p q')
    Delta = If(a > p + q, a, p + q)
    d1 = zmin(a, p + q, p + b)
    s = Solver()
    s.add(a > b, b >= 1, p >= 1, q >= 1, Not(Delta * zpos(d1 - (a - b + q)) <= p * b))
    r = s.check()
    print('int   crude bound Delta*(delta_1-s)^+ <= pb            ', 'proved' if r == unsat else r)


run(False)
run(True)
crude_bound()
