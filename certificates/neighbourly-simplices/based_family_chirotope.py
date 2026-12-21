"""SAT test of whether a 4-code can be the code of a based neighbourly family in R^4.

A based family of 4-simplices lies in t >= 0 and every member has a facet in H = {t = 0}.
Write each hyperplane as a vector a in R^5 acting on (x, y, z, t, 1): the code's positions,
H = (0, 0, 0, 1, 0), and g = (0, 0, 0, 0, 1), whose sign on a point is + for every finite
point.  After a small perturbation of the code's hyperplanes, every five of these vectors
are linearly independent, and the signs chi of their 5 x 5 determinants satisfy:

1. Grassmann-Pluecker: for distinct x1, x2, x3, a, b, c, d, the three signs
   chi(x a b) chi(x c d), -chi(x a c) chi(x b d), chi(x a d) chi(x b c) are not all equal.
2. Vertices: for a simplex with facets e and F (four more), the point where the hyperplanes
   of F meet is finite and lies strictly on the inner side s_e of e:
   chi(F e) chi(F g) = s_e.
3. Contacts: two simplices that conflict at position k have facets on hyperplane k that
   overlap in a 3-dimensional set, so some point has sign 0 on k, + on g and on H, and the
   side sign of either simplex on every other facet hyperplane.  This sign vector is
   orthogonal to every circuit among those hyperplanes: for six of them T = (t0 < ... < t5)
   the circuit is C_tm = (-1)^m chi(T without tm), and the nonzero products X_t C_t take
   both signs.

Every condition is open, so a realisation can be perturbed into general position keeping all
of them, and the perturbation keeps H and g.  An unsatisfiable formula therefore proves that
the code is not the code of a based neighbourly family, pierced or not.

    python3 based_family_chirotope.py CODES [--dimacs DIR] [--only N] [--expect-unsat]
    python3 based_family_chirotope.py CODES --verify-coverage

CODES holds codes over 0/1/* separated by blank lines (ten-word-codes.txt).  Each pure
shared column is split into private columns first, and words with fewer than four bits are
padded with private positions.  Without --dimacs the formulas are solved with CaDiCaL
through python-sat and one line per code is printed.

Splitting and padding keep realisability.  Padding only writes out private positions that
the text omits (a bit swap there fixes their bit).  A pure shared column c is never a
conflict position: give each word that uses c its own copy of hyperplane c.  The family
does not move, so conditions 2 and 3 still hold, and the general-position perturbation
above separates the copies.  A realisation of a code thus gives one of its split, so UNSAT
for the split refutes the code.

--verify-coverage skips chirotope solving.  It checks that every code in CODES is a
triangle-free neighbourly 4-code with 10 words, distinct supports included, before any
column is split.  It then runs the uncapped SAT classification classify_largest.classify()
for classify_largest.py 4 10 5 and requires the split-pure classes of CODES to equal those
of the classification.  So the refuted codes represent every class it finds.
"""
import argparse
import itertools
import os

from pysat.formula import CNF
from pysat.solvers import Solver

from classify_largest import certificate, check, classify

COVERAGE_K, COVERAGE_R, COVERAGE_SIDE_MAX = 4, 10, 5
COVERAGE_CLASSES, COVERAGE_SPLIT_CLASSES = 66, 48


def read_codes(path):
    codes, cur = [], []
    for line in open(path):
        line = line.strip()
        if line.startswith("#"):
            continue
        if not line:
            if cur:
                codes.append(cur)
            cur = []
        else:
            cur.append(line)
    if cur:
        codes.append(cur)
    return codes


def split_pure(rows):
    """Replace each shared column whose words all carry one bit by one private column per word."""
    cols = []
    for c in range(len(rows[0])):
        users = [r for r, w in enumerate(rows) if w[c] != "*"]
        if len({rows[r][c] for r in users}) == 1 and len(users) >= 2:
            for r in users:
                cols.append([w[c] if q == r else "*" for q, w in enumerate(rows)])
        elif users:
            cols.append([w[c] for w in rows])
    return ["".join(col[r] for col in cols) for r in range(len(rows))]


def perm_sign(seq):
    s = 1
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                s = -s
    return s


def build(rows, k=4):
    """CNF over chi of the sorted 5-subsets; returns (cnf, number of hyperplanes, kinds).

    kinds maps 'gp', 'vertex' and 'contact' to the range of clause indices of that kind."""
    words = [{c: (1 if ch == "1" else -1) for c, ch in enumerate(w) if ch != "*"} for w in rows]
    nxt = len(rows[0])
    for w in words:  # private positions for words with fewer than k bits
        while len(w) < k:
            w[nxt] = 1
            nxt += 1
    pos = sorted({p for w in words for p in w})
    idx = {p: n for n, p in enumerate(pos)}
    H, g = len(pos), len(pos) + 1
    n = len(pos) + 2
    side = [{idx[p]: s for p, s in w.items()} | {H: 1} for w in words]
    var = {t: i + 1 for i, t in enumerate(itertools.combinations(range(n), 5))}

    def lit(tup, sign=1):
        """Literal true iff sign * chi(tup) = +1, for a tuple of distinct hyperplanes."""
        v = var[tuple(sorted(tup))]
        return v if perm_sign(tup) * sign > 0 else -v

    cnf = CNF()
    cnf.append([var[tuple(range(5))]])  # chi and -chi describe the same configuration
    kinds = {}
    start = len(cnf.clauses)
    for x in itertools.combinations(range(n), 3):
        rest = [e for e in range(n) if e not in x]
        for a, b, c, d in itertools.combinations(rest, 4):
            terms = [((*x, a, b), (*x, c, d), 1), ((*x, a, c), (*x, b, d), -1), ((*x, a, d), (*x, b, c), 1)]
            lits = [(lit(t1), lit(t2), s) for t1, t2, s in terms]
            for target in (1, -1):
                # forbid every assignment in which all three terms equal target
                for first in itertools.product((1, -1), repeat=3):
                    clause = []
                    for (l1, l2, s), v1 in zip(lits, first):
                        v2 = v1 * s * target
                        clause += [-l1 if v1 > 0 else l1, -l2 if v2 > 0 else l2]
                    cnf.append(clause)
    kinds["gp"] = (start, len(cnf.clauses))
    start = len(cnf.clauses)
    for w in side:
        facets = sorted(w)
        for e in facets:
            F = [f for f in facets if f != e]
            le, lg = lit((*F, e)), lit((*F, g), w[e])
            cnf.extend([[-le, lg], [le, -lg]])
    kinds["vertex"] = (start, len(cnf.clauses))
    start = len(cnf.clauses)
    for i, j in itertools.combinations(range(len(side)), 2):
        conf = [p for p in side[i] if p in side[j] and side[i][p] != side[j][p]]
        if len(conf) != 1:
            raise ValueError("not a neighbourly code")
        k0 = conf[0]
        X = {k0: 0, g: 1}
        for w in (side[i], side[j]):
            for p, s in w.items():
                if p != k0:
                    X[p] = s
        for T in itertools.combinations(sorted(X), 6):
            prods = []
            for m, t in enumerate(T):
                if X[t]:
                    prods.append(lit(tuple(u for u in T if u != t), X[t] * (-1) ** m))
            cnf.append(prods)
            cnf.append([-l for l in prods])
    kinds["contact"] = (start, len(cnf.clauses))
    return cnf, n, kinds


def verify_coverage(path):
    """Match the codes in path against classify_largest.py 4 10 5 after split_pure.

    Returns (classified classes, split-pure classes, codes in path); raises RuntimeError
    on any malformed code, unexpected class count, or missing or extra split-pure class."""
    k, R = COVERAGE_K, COVERAGE_R
    codes = read_codes(path)
    # Validate every code as written, before split_pure: splitting a shared pure column
    # can turn two words with identical supports into words with distinct supports.
    for num, rows in enumerate(codes):
        if len(rows) != R:
            raise RuntimeError(f"code {num:02d} of {path}: {len(rows)} words, expected {R}")
        if len({len(w) for w in rows}) != 1 or not set("".join(rows)) <= set("01*"):
            raise RuntimeError(f"code {num:02d} of {path}: words must be equal-length strings over 0/1/*")
        try:
            check(rows, k, triangles=False)
        except RuntimeError as e:
            raise RuntimeError(f"code {num:02d} of {path}: {e}") from e
    file_split = {certificate(split_pure(rows), k) for rows in codes}
    spec = f"classify_largest.py {k} {R} {COVERAGE_SIDE_MAX}"
    classified = classify(k, R, COVERAGE_SIDE_MAX, triangles=False, cap=None,
                          log=lambda line: print(line, flush=True))
    if len(classified) != COVERAGE_CLASSES:
        raise RuntimeError(f"{spec} gave {len(classified)} classes, expected {COVERAGE_CLASSES}")
    classified_split = {certificate(split_pure(words), k) for words, _ in classified.values()}
    if len(classified_split) != COVERAGE_SPLIT_CLASSES:
        raise RuntimeError(f"{spec} gave {len(classified_split)} split-pure classes, "
                           f"expected {COVERAGE_SPLIT_CLASSES}")
    missing = classified_split - file_split
    extra = file_split - classified_split
    problems = []
    if missing:
        problems.append(f"{len(missing)} of {len(classified_split)} split-pure classes of {spec} "
                        f"are missing from {path}")
    if extra:
        problems.append(f"{len(extra)} split-pure classes of {path} do not occur in {spec}")
    if problems:
        raise RuntimeError("; ".join(problems))
    return len(classified), len(classified_split), len(codes)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("codes")
    ap.add_argument("--dimacs", help="write code-NN.cnf into this directory instead of solving")
    ap.add_argument("--only", type=int, help="handle only the code with this index")
    ap.add_argument("--expect-unsat", action="store_true", help="exit non-zero if any code is SAT")
    ap.add_argument("--verify-coverage", action="store_true",
                    help="instead of solving, check that CODES cover classify_largest.py 4 10 5")
    args = ap.parse_args()
    if args.verify_coverage:
        if args.dimacs or args.only is not None or args.expect_unsat:
            ap.error("--verify-coverage cannot be combined with --dimacs, --only or --expect-unsat")
        try:
            n_classes, n_split, n_codes = verify_coverage(args.codes)
        except RuntimeError as e:
            raise SystemExit(f"coverage check failed: {e}")
        print(f"coverage OK: {n_classes} classified classes -> {n_split} split-pure classes "
              f"matched by {n_codes} file codes", flush=True)
        return
    sat_codes = []
    solved = 0
    for num, rows in enumerate(read_codes(args.codes)):
        if args.only is not None and num != args.only:
            continue
        cnf, n, _ = build(split_pure(rows))
        if args.dimacs:
            os.makedirs(args.dimacs, exist_ok=True)
            cnf.to_file(os.path.join(args.dimacs, f"code-{num:02d}.cnf"))
            print(f"code {num:02d}: {n} hyperplanes, {cnf.nv} variables, {len(cnf.clauses)} clauses", flush=True)
            continue
        with Solver(name="cadical195", bootstrap_with=cnf.clauses) as s:
            is_sat = s.solve()
            answer = "SAT" if is_sat else "UNSAT"
        solved += 1
        print(f"code {num:02d}: {n} hyperplanes, {len(cnf.clauses)} clauses, {answer}", flush=True)
        if is_sat:
            sat_codes.append(num)
    if not args.dimacs:
        print(f"{solved} codes: {len(sat_codes)} SAT, {solved - len(sat_codes)} UNSAT", flush=True)
    if args.expect_unsat and sat_codes:
        raise SystemExit(f"expected UNSAT, got SAT for code(s): {sat_codes}")


if __name__ == "__main__":
    main()
