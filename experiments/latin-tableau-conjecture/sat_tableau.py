"""Find a Latin tableau of shape lam and type mu by SAT (independent of the
block construction).  Variables x[cell, c]; each cell exactly one colour;
each colour at most once per row and per column; colour c used exactly mu[c]
times (cardinality encoding)."""
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver
from common import cells, conj


def sat_find(lam, mu, solver='cd15'):
    pool = IDPool()
    cs = cells(lam)
    K = len(mu)
    X = lambda cell, c: pool.id(('x', cell, c))
    clauses = []

    def amo(lits):
        if len(lits) > 1:
            clauses.extend(CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.seqcounter).clauses)

    for cell in cs:
        lits = [X(cell, c) for c in range(K)]
        clauses.append(lits)
        amo(lits)
    for c in range(K):
        for i, L in enumerate(lam):
            amo([X((i, j), c) for j in range(L)])
        for j, H in enumerate(conj(lam)):
            amo([X((i, j), c) for i in range(H)])
        lits = [X(cell, c) for cell in cs]
        clauses.extend(CardEnc.equals(lits, mu[c], vpool=pool, encoding=EncType.totalizer).clauses)
    with Solver(name=solver, bootstrap_with=clauses) as s:
        if not s.solve():
            return None
        model = set(l for l in s.get_model() if l > 0)
    T = {}
    for cell in cs:
        for c in range(K):
            if X(cell, c) in model:
                T[cell] = c
    return T
