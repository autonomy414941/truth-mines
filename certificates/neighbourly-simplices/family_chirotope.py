"""SAT test of whether a 5-code can be the code of a neighbourly family of 4-simplices in R^4.

Write each hyperplane of the code as a vector in R^5 acting on (x, y, z, t, 1), and add g =
(0, 0, 0, 0, 1), whose sign on a point is + for every finite point.  After a small
perturbation of the code's hyperplanes, every five of these vectors are linearly independent,
and the signs chi of their 5 x 5 determinants satisfy:

1. Vertices: for a simplex with facets e and F (four more), the point where the hyperplanes of
   F meet is finite and lies strictly on the inner side s_e of e: chi(F e) chi(F g) = s_e.
2. Contacts: two simplices that conflict at position k have facets on hyperplane k that
   overlap in a 3-dimensional set, so some point has sign 0 on k, + on g, and the side sign of
   either simplex on every other facet hyperplane.  This sign vector is orthogonal to every
   circuit among those hyperplanes: for six of them T = (t0 < ... < t5) the circuit is
   C_tm = (-1)^m chi(T without tm), and the nonzero products X_t C_t take both signs.
3. Grassmann-Pluecker: for distinct x1, x2, x3, a, b, c, d, the three signs
   chi(x a b) chi(x c d), -chi(x a c) chi(x b d), chi(x a d) chi(x b c) are not all equal.

These are the conditions of based_family_chirotope.py without the base hyperplane.  Every
condition is open, so a realisation can be perturbed into general position keeping them.
Conditions 1 and 2 are added at once; the relations 3 are added lazily: solve, check every
relation against the model, add violated ones (at most --cap a round), repeat.  UNSAT at any
round proves that the code is the code of no neighbourly family; a model that violates no
relation is a uniform oriented matroid that meets every condition (SAT), which proves nothing
about realisability.  Positions are not split: a pure column stays one hyperplane.

    python3 family_chirotope.py CODEFILE [--dimacs F] [--cap N]
    python3 family_chirotope.py CODEFILE --check-signs SIGNS.npy

CODEFILE holds one word over 0/1/* per line.  --dimacs writes the refuted clauses on UNSAT.
--check-signs counts the clauses and relations violated by given signs (numpy int8 array of
+1/-1, one per variable; variable 1 + sum_r C(c_r, r + 1) is the sorted 5-subset c_0 < ... <
c_4, positions in column order and g last) and solves nothing.
"""
import argparse
import itertools
import time
from math import comb

import numpy as np
from pysat.solvers import Solver


def perm_sign(seq):
    s = 1
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                s = -s
    return s


class Formula:
    def __init__(self, rows):
        words = [{c: (1 if ch == "1" else -1) for c, ch in enumerate(w) if ch != "*"} for w in rows]
        nxt = len(rows[0])
        for w in words:  # private positions for words with fewer than five bits
            while len(w) < 5:
                w[nxt] = 1
                nxt += 1
        pos = sorted({p for w in words for p in w})
        idx = {p: i for i, p in enumerate(pos)}
        self.g = len(pos)
        self.n = len(pos) + 1
        self.nvar = comb(self.n, 5)
        self.binom = np.array([[comb(c, r) for r in range(6)] for c in range(self.n + 1)], dtype=np.int64)
        side = [{idx[p]: s for p, s in w.items()} for w in words]
        g = self.g
        self.clauses = [[1]]  # chi and -chi describe the same configuration
        for w in side:
            facets = sorted(w)
            for e in facets:
                F = [f for f in facets if f != e]
                le, lg = self.lit((*F, e)), self.lit((*F, g), w[e])
                self.clauses += [[-le, lg], [le, -lg]]
        for i, j in itertools.combinations(range(len(side)), 2):
            conf = [p for p in side[i] if p in side[j] and side[i][p] != side[j][p]]
            if len(conf) != 1:
                raise ValueError("not a neighbourly code")
            k = conf[0]
            X = {k: 0, g: 1}
            for w in (side[i], side[j]):
                for p, s in w.items():
                    if p != k:
                        X[p] = s
            for T in itertools.combinations(sorted(X), 6):
                prods = [self.lit(tuple(u for u in T if u != t), X[t] * (-1) ** m)
                         for m, t in enumerate(T) if X[t]]
                self.clauses += [prods, [-l for l in prods]]
        self.triples = list(itertools.combinations(range(self.n), 3))
        self.relations = len(self.triples) * comb(self.n - 3, 4)

    def lit(self, tup, sign=1):
        """Literal true iff sign * chi(tup) = +1; variables are numbered by colex rank."""
        v = 1 + sum(comb(c, r + 1) for r, c in enumerate(sorted(tup)))
        return v if perm_sign(tup) * sign > 0 else -v

    def lit_arr(self, T):
        inv = np.zeros(len(T), dtype=np.int64)
        for i in range(5):
            for j in range(i + 1, 5):
                inv += T[:, i] > T[:, j]
        S = np.sort(T, axis=1)
        v = 1 + sum(self.binom[S[:, r], r + 1] for r in range(5))
        return np.where(inv % 2 == 0, v, -v)

    def relations_for(self, x):
        """The relations with first three elements x, as rows of six signed literals."""
        rest = [e for e in range(self.n) if e not in x]
        Q4 = np.array(list(itertools.combinations(rest, 4)), dtype=np.int64)
        X3 = np.broadcast_to(np.array(x, dtype=np.int64), (len(Q4), 3))
        a, b, c, d = Q4[:, 0:1], Q4[:, 1:2], Q4[:, 2:3], Q4[:, 3:4]
        cols = [np.hstack([X3, p, q]) for p, q in ((a, b), (c, d), (a, c), (b, d), (a, d), (b, c))]
        return np.stack([self.lit_arr(C) for C in cols], axis=1)

    def violated_relations(self, val):
        out = []
        for x in self.triples:
            rel = self.relations_for(x)
            v = val[np.abs(rel) - 1] * np.sign(rel)
            t1, t2, t3 = v[:, 0] * v[:, 1], -v[:, 2] * v[:, 3], v[:, 4] * v[:, 5]
            out.append(rel[(t1 == t2) & (t2 == t3)])
        return np.concatenate(out)

    @staticmethod
    def relation_clauses(r):
        l = list(map(int, r))
        lits = [(l[0], l[1], 1), (l[2], l[3], -1), (l[4], l[5], 1)]
        out = []
        for target in (1, -1):
            for first in itertools.product((1, -1), repeat=3):
                cl = []
                for (l1, l2, s), v1 in zip(lits, first):
                    v2 = v1 * s * target
                    cl += [-l1 if v1 > 0 else l1, -l2 if v2 > 0 else l2]
                out.append(cl)
        return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("code")
    ap.add_argument("--dimacs", help="on UNSAT, write the refuted clauses here")
    ap.add_argument("--cap", type=int, default=300000, help="most relations added in one round")
    ap.add_argument("--check-signs", help="count what these signs violate instead of solving")
    ap.add_argument("--expect-unsat", action="store_true", help="exit non-zero if formula is SAT")
    args = ap.parse_args()
    rows = [l.strip() for l in open(args.code) if l.strip() and not l.startswith("#")]
    f = Formula(rows)
    print(f"hyperplanes {f.n - 1} and g, variables {f.nvar}, clauses {len(f.clauses)}, "
          f"three-term relations {f.relations}", flush=True)
    if args.check_signs:
        val = np.load(args.check_signs).astype(np.int64)
        if len(val) != f.nvar:
            raise ValueError(f"sign array length {len(val)} != nvar {f.nvar}")
        bad = sum(1 for cl in f.clauses if not any((val[abs(l) - 1] > 0) == (l > 0) for l in cl))
        print(f"signs violate {bad} of {len(f.clauses)} clauses and "
              f"{len(f.violated_relations(val))} of {f.relations} relations", flush=True)
        return
    extra, added = [], 0
    with Solver(name="cadical195", bootstrap_with=f.clauses) as solver:
        for rnd in itertools.count():
            t0 = time.time()
            if not solver.solve():
                print(f"round {rnd}: UNSAT", flush=True)
                if args.dimacs:
                    with open(args.dimacs, "w") as out:
                        out.write(f"p cnf {f.nvar} {len(f.clauses) + len(extra)}\n")
                        for cl in f.clauses + extra:
                            out.write(" ".join(map(str, cl)) + " 0\n")
                return
            model = np.array(solver.get_model()[:f.nvar])
            # variables in no clause yet are missing from the model; any value works for them
            model = np.concatenate([model, np.arange(len(model) + 1, f.nvar + 1)])
            bad = f.violated_relations(np.where(model > 0, 1, -1))
            print(f"round {rnd}: SAT, {len(bad)} violated relations, {added} added before, "
                  f"{time.time() - t0:.0f}s", flush=True)
            if len(bad) == 0:
                print("SAT: a uniform oriented matroid meets every condition", flush=True)
                if args.expect_unsat:
                    raise SystemExit("expected UNSAT, got SAT")
                return
            if len(bad) > args.cap:
                bad = bad[np.random.default_rng(rnd).choice(len(bad), args.cap, replace=False)]
            for r in bad:
                for cl in f.relation_clauses(r):
                    solver.add_clause(cl)
                    if args.dimacs:
                        extra.append(cl)
            added += len(bad)


if __name__ == "__main__":
    main()
