"""Cube of the neighbourly k-code model fixed by a largest mixed column.

Column 0 is a mixed column of the largest size t = a + b, with a >= b: rows
0..a-1 carry bit 0 there, rows a..a+b-1 carry bit 1, and the other rows have
no bit there.  Every shared column has at most t bits and every side at most
min(side_max, t - 1) bits, except that column 0 has sides a and b, and at
least R - 1 columns are mixed.  Rows are lex-ordered (by support) inside the
three blocks, and columns 1..N-1 are lex-ordered by support.  The cubes
(a, b) with b <= a <= side_max cover all codes; cube_bounds.py gives N for
each cube.

    python3 largest_column_cubes.py k R N a b [--no-triangle] [--side-max S] [--dimacs F]
"""
import argparse
import itertools
import time

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def atmost(cnf, pool, lits, bound):
    cnf.extend(CardEnc.atmost(lits, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses)


def lex_geq(cnf, pool, A, B, tag):
    """Lexicographic A >= B for equal-length lists of literals."""
    prev = None
    for i in range(len(A)):
        cl = [-B[i], A[i]]
        if prev is not None:
            cl = [-prev] + cl
        cnf.append(cl)
        if i == len(A) - 1:
            break
        eq = pool.id(("lexeq", tag, i))
        if prev is not None:
            cnf.append([-eq, prev])
        cnf.append([-eq, -A[i], B[i]])
        cnf.append([-eq, A[i], -B[i]])
        base = [] if prev is None else [-prev]
        cnf.append(base + [eq, -A[i], -B[i]])
        cnf.append(base + [eq, A[i], B[i]])
        prev = eq


def build(k, R, N, a, b, no_triangle, side_max):
    pool = IDPool()
    cnf = CNF()
    Z = lambda r, c: pool.id(("z", r, c))
    O = lambda r, c: pool.id(("o", r, c))
    Sv = lambda r, c: pool.id(("s", r, c))
    t = a + b
    for r in range(R):
        for c in range(N):
            cnf.append([-Z(r, c), -O(r, c)])
            cnf.append([-Sv(r, c), Z(r, c), O(r, c)])
            cnf.append([Sv(r, c), -Z(r, c)])
            cnf.append([Sv(r, c), -O(r, c)])
        atmost(cnf, pool, [Sv(r, c) for c in range(N)], k)
    # column 0
    for r in range(R):
        if r < a:
            cnf.append([Z(r, 0)])
        elif r < t:
            cnf.append([O(r, 0)])
        else:
            cnf.append([-Sv(r, 0)])
    # sizes of the other columns
    side = min(side_max, t - 1)
    for c in range(1, N):
        atmost(cnf, pool, [Sv(r, c) for r in range(R)], t)
        for V in (Z, O):
            atmost(cnf, pool, [V(r, c) for r in range(R)], side)
    # Graham-Pollak: the mixed columns partition the edges of K_R into complete
    # bipartite graphs, so at least R - 1 columns are mixed
    mixed = []
    for c in range(N):
        m = pool.id(("mixed", c))
        cnf.append([-m] + [Z(r, c) for r in range(R)])
        cnf.append([-m] + [O(r, c) for r in range(R)])
        mixed.append(m)
    cnf.extend(CardEnc.atleast(mixed, bound=R - 1, vpool=pool, encoding=EncType.seqcounter).clauses)
    # full rows have distinct supports
    full = {}
    for r in range(R):
        f = pool.id(("full", r))
        full[r] = f
        lits = [Sv(r, c) for c in range(N)]
        for cl in CardEnc.atleast(lits, bound=k, vpool=pool, encoding=EncType.seqcounter).clauses:
            cnf.append(cl + [-f])
        for cl in CardEnc.atmost(lits, bound=k - 1, vpool=pool, encoding=EncType.seqcounter).clauses:
            cnf.append(cl + [f])
    for r, s in itertools.combinations(range(R), 2):
        xs, diffs = [], []
        for c in range(N):
            x = pool.id(("x", r, s, c))
            p = pool.id(("p", r, s, c))
            q = pool.id(("q", r, s, c))
            cnf.extend([[-p, Z(r, c)], [-p, O(s, c)], [p, -Z(r, c), -O(s, c)]])
            cnf.extend([[-q, O(r, c)], [-q, Z(s, c)], [q, -O(r, c), -Z(s, c)]])
            cnf.extend([[-x, p, q], [x, -p], [x, -q]])
            xs.append(x)
            d = pool.id(("d", r, s, c))
            cnf.extend([[-d, Sv(r, c), Sv(s, c)], [-d, -Sv(r, c), -Sv(s, c)],
                        [d, -Sv(r, c), Sv(s, c)], [d, Sv(r, c), -Sv(s, c)]])
            diffs.append(d)
        cnf.extend(CardEnc.equals(xs, bound=1, vpool=pool, encoding=EncType.seqcounter).clauses)
        cnf.append([-full[r], -full[s]] + diffs)
    if no_triangle:
        for r, s, u in itertools.combinations(range(R), 3):
            es = []
            for c in range(N):
                e = pool.id(("e", r, s, u, c))
                cnf.append([e, -Z(r, c), -Z(s, c), -Z(u, c)])
                cnf.append([e, -O(r, c), -O(s, c), -O(u, c)])
                es.append(e)
            atmost(cnf, pool, es, k - 3)
    # bit normalisation in columns 1..N-1
    for c in range(1, N):
        for r in range(R):
            cnf.append([-O(r, c)] + [Sv(q, c) for q in range(r)])
    # lex order of rows inside the blocks and of columns 1..N-1
    for lo, hi in ((0, a), (a, t), (t, R)):
        for r in range(lo, hi - 1):
            lex_geq(cnf, pool, [Sv(r, c) for c in range(1, N)], [Sv(r + 1, c) for c in range(1, N)], ("row", r))
    for c in range(1, N - 1):
        lex_geq(cnf, pool, [Sv(r, c) for r in range(R)], [Sv(r, c + 1) for r in range(R)], ("col", c))
    return cnf, pool


def main():
    ap = argparse.ArgumentParser()
    for name in ("k", "R", "N", "a", "b"):
        ap.add_argument(name, type=int)
    ap.add_argument("--no-triangle", action="store_true")
    ap.add_argument("--side-max", type=int, required=True)
    ap.add_argument("--dimacs")
    ap.add_argument("--expect-unsat", action="store_true", help="exit non-zero if formula is SAT")
    args = ap.parse_args()
    if not (1 <= args.b <= args.a <= args.side_max):
        raise ValueError(f"invalid cube bounds: b={args.b}, a={args.a}, side_max={args.side_max}")
    t0 = time.time()
    cnf, pool = build(args.k, args.R, args.N, args.a, args.b, args.no_triangle, args.side_max)
    print(f"vars {cnf.nv} clauses {len(cnf.clauses)} built in {time.time() - t0:.1f}s", flush=True)
    if args.dimacs:
        cnf.to_file(args.dimacs)
        return
    with Solver(name="cadical195", bootstrap_with=cnf.clauses) as s:
        ok = s.solve()
        print("SAT" if ok else "UNSAT", f"in {time.time() - t0:.1f}s", flush=True)
        if ok:
            # the shared columns of each word; check_code.py adds the private ones
            true = {lit for lit in s.get_model() if lit > 0}
            for r in range(args.R):
                print("".join("0" if pool.id(("z", r, c)) in true else "1" if pool.id(("o", r, c)) in true
                              else "*" for c in range(args.N)))
            if args.expect_unsat:
                raise SystemExit("expected UNSAT, got SAT")


if __name__ == "__main__":
    main()
