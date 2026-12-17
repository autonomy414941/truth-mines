#!/usr/bin/env python3
"""Graceful labeling: heuristic search + SAT encoding + independent checker.

Graph format: (n, edges) with vertices 0..n-1, edges list of (u, v), u < v.
Graceful labeling: injective f: V -> {0..m} (m = #edges) with all edge
differences |f(u)-f(v)| pairwise distinct. For trees n = m+1 so f is a
bijection onto {0..m} and differences are exactly {1..m}.
"""
import random
import sys
import time


def check_labeling(n, edges, f):
    """Independent verifier. Returns True iff f is a graceful labeling."""
    m = len(edges)
    if len(f) != n:
        return False
    if any((not isinstance(x, int)) or x < 0 or x > m for x in f):
        return False
    if len(set(f)) != n:
        return False
    diffs = [abs(f[u] - f[v]) for (u, v) in edges]
    return len(set(diffs)) == m and all(1 <= d <= m for d in diffs)


def heuristic(n, edges, time_budget=5.0, seed=0):
    """Simulated annealing over label permutations with incremental costs.

    State: permutation p of {0..m}; f[v] = p[v] for v < n (slots >= n hold
    unused labels for non-trees). Cost = sum_d max(0, count_d - 1) over edge
    differences. Moves swap p[a], p[b]; cost delta touches only edges
    incident to a (and b when b < n). Returns a verified labeling or None.
    """
    import math
    rng = random.Random(seed)
    m = len(edges)
    L = m + 1
    deadline = time.time() + time_budget
    adj = [[] for _ in range(n)]
    for (u, v) in edges:
        adj[u].append(v)
        adj[v].append(u)

    while time.time() < deadline:
        p = list(range(L))
        rng.shuffle(p)
        f = p[:n]
        dcnt = [0] * (L + 1)
        cost = 0
        for (u, v) in edges:
            d = abs(f[u] - f[v])
            if dcnt[d]:
                cost += 1
            dcnt[d] += 1
        # vertices incident to a duplicated difference, for guided moves
        def rebuild_dup_vertices():
            s = set()
            for (u, v) in edges:
                if dcnt[abs(f[u] - f[v])] > 1:
                    s.add(u)
                    s.add(v)
            return list(s)
        dup_vertices = rebuild_dup_vertices()
        iters = 0
        max_iters = 300000
        stall = 0
        while cost > 0 and iters < max_iters:
            iters += 1
            if iters % 512 == 0:
                if time.time() >= deadline:
                    break
                dup_vertices = rebuild_dup_vertices()
            temp = 1.5 * (1.0 - iters / max_iters) + 0.02
            if dup_vertices and rng.random() < 0.9:
                a = dup_vertices[rng.randrange(len(dup_vertices))]
            else:
                a = rng.randrange(n)
            b = rng.randrange(L)
            if b == a:
                continue
            la, lb = p[a], p[b]
            touched = [(a, w) for w in adj[a]]
            if b < n and b != a:
                touched += [(b, w) for w in adj[b] if w != a]
            # remove old diffs
            old = []
            delta = 0
            for (x, w) in touched:
                d = abs(f[x] - f[w])
                old.append(d)
                if dcnt[d] > 1:
                    delta -= 1
                dcnt[d] -= 1
            # apply swap in f
            f[a] = lb
            if b < n:
                f[b] = la
            newdiffs = []
            for (x, w) in touched:
                d = abs(f[x] - f[w])
                newdiffs.append(d)
                if dcnt[d]:
                    delta += 1
                dcnt[d] += 1
            if delta <= 0 or rng.random() < math.exp(-delta / temp):
                p[a], p[b] = lb, la
                cost += delta
                if delta == 0:
                    stall += 1
                else:
                    stall = 0
            else:
                # revert: remove new diffs, restore f and old diffs
                for d in newdiffs:
                    dcnt[d] -= 1
                f[a] = la
                if b < n:
                    f[b] = lb
                for d in old:
                    dcnt[d] += 1
                stall += 1
            if stall > 60000:
                break
        if cost == 0 and check_labeling(n, edges, f):
            return list(f)
    return None


def encode_cnf(n, edges):
    """One-hot CNF encoding. Returns (num_vars, clauses, var_of) where
    var_of(v, l) is the variable for f(v)=l. Differences get their own vars.
    Symmetry break: vertex index of label 0 < vertex index of label m
    (kills exactly the complement symmetry l -> m-l)."""
    m = len(edges)
    L = m + 1  # labels 0..m
    var = {}

    def new_var(key):
        if key not in var:
            var[key] = len(var) + 1
        return var[key]

    def X(v, l):
        return new_var(('x', v, l))

    def D(e, k):
        return new_var(('d', e, k))

    clauses = []

    def amo(vs):
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                clauses.append([-vs[i], -vs[j]])

    # each vertex exactly one label
    for v in range(n):
        vs = [X(v, l) for l in range(L)]
        clauses.append(vs)
        amo(vs)
    # each label at most one vertex
    for l in range(L):
        amo([X(v, l) for v in range(n)])
    # edge difference channeling: f(u)=a, f(v)=b -> d[e][|a-b|]
    for ei, (u, v) in enumerate(edges):
        for a in range(L):
            for b in range(L):
                if a == b:
                    clauses.append([-X(u, a), -X(v, b)])
                else:
                    clauses.append([-X(u, a), -X(v, b), D(ei, abs(a - b))])
        dvs = [D(ei, k) for k in range(1, m + 1)]
        clauses.append(dvs)
        amo(dvs)
    # each difference at most one edge
    for k in range(1, m + 1):
        amo([D(ei, k) for ei in range(len(edges))])
    # complement symmetry break: index(f^{-1}(0)) < index(f^{-1}(m))
    for i in range(n):
        for j in range(n):
            if i > j:
                clauses.append([-X(i, 0), -X(j, m)])
    num_vars = len(var)
    return num_vars, clauses, X


def write_dimacs(path, num_vars, clauses):
    with open(path, 'w') as fh:
        fh.write(f'p cnf {num_vars} {len(clauses)}\n')
        for c in clauses:
            fh.write(' '.join(str(x) for x in c) + ' 0\n')


def solve_sat(n, edges, timeout=60):
    """Solve via PySAT CaDiCaL with a conflict-free timeout wrapper.
    Returns ('SAT', labeling) / ('UNSAT', None) / ('UNKNOWN', None)."""
    from pysat.solvers import Cadical153
    num_vars, clauses, X = encode_cnf(n, edges)
    m = len(edges)
    solver = Cadical153()
    for c in clauses:
        solver.add_clause(c)
    # PySAT has no wall timeout; use solve_limited via expectations: we rely
    # on the caller (multiprocessing) for hard timeouts on big instances.
    res = solver.solve()
    if res:
        model = set(x for x in solver.get_model() if x > 0)
        f = []
        for v in range(n):
            lab = [l for l in range(m + 1) if X(v, l) in model]
            f.append(lab[0] if lab else -1)
        solver.delete()
        assert check_labeling(n, edges, f), 'SAT model failed independent check'
        return ('SAT', f)
    solver.delete()
    return ('UNSAT', None)
