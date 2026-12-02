"""Classify the triangle-free neighbourly k-codes with R words up to equivalence.

With --triangles it classifies all neighbourly k-codes with R words instead; side_max must
then bound the sides by M_(k-1), the largest neighbourly (k-1)-code, not by T_(k-1).

Equivalence: permuting words, permuting positions, and swapping 0 and 1 at a
position.  Every cube (a, b) of largest_column_cubes.py is enumerated with
blocking clauses, each solution is padded with private positions, and the
classes are told apart by a nauty certificate of the word/position graph.

    python classify_largest.py k R side_max [--cap C] [--triangles]
"""
import argparse
import collections
import itertools
import time

import pynauty
from pysat.solvers import Solver

from cube_bounds import cubes
from largest_column_cubes import build
from tree_code import tree_code, render


def columns_of(words, k):
    """Return (private counts, shared columns); a shared column is (zeros, ones), sets of word indices.

    A word's private count is k minus its bits in columns shared with another word."""
    private = [k] * len(words)
    cols = []
    for c in range(len(words[0])):
        z = frozenset(r for r, w in enumerate(words) if w[c] == "0")
        o = frozenset(r for r, w in enumerate(words) if w[c] == "1")
        if len(z) + len(o) >= 2:
            cols.append((z, o))
            for r in z | o:
                private[r] -= 1
    return private, cols


def certificate(words, k):
    private, cols = columns_of(words, k)
    R = len(words)
    adj = collections.defaultdict(set)
    # vertices: words 0..R-1, then per column: column node, side 0, side 1
    for i, (z, o) in enumerate(cols):
        c, s0, s1 = R + 3 * i, R + 3 * i + 1, R + 3 * i + 2
        adj[c] |= {s0, s1}
        for r in z:
            adj[s0].add(r)
        for r in o:
            adj[s1].add(r)
    nv = R + 3 * len(cols)
    groups = collections.defaultdict(set)
    for r in range(R):
        groups[("w", private[r])].add(r)
    for i in range(len(cols)):
        groups[("c",)].add(R + 3 * i)
        groups[("s",)] |= {R + 3 * i + 1, R + 3 * i + 2}
    keys = sorted(groups)
    g = pynauty.Graph(nv, adjacency_dict={v: sorted(adj[v]) for v in adj}, vertex_coloring=[groups[key] for key in keys])
    return (tuple(keys), tuple(len(groups[key]) for key in keys), pynauty.certificate(g))


def profile(words, k):
    """Sorted (larger side, smaller side, stars) of every shared column, and private counts."""
    private, cols = columns_of(words, k)
    R = len(words)
    return sorted(((max(len(z), len(o)), min(len(z), len(o)), R - len(z) - len(o)) for z, o in cols),
                  reverse=True), sorted(private, reverse=True)


def check(words, k, triangles=False):
    assert all(sum(ch != "*" for ch in w) <= k for w in words)
    for u, v in itertools.combinations(words, 2):
        assert sum({a, b} == {"0", "1"} for a, b in zip(u, v)) == 1
    for u, v, w in ([] if triangles else itertools.combinations(words, 3)):
        assert sum(a == b == c != "*" for a, b, c in zip(u, v, w)) <= k - 3


def main():
    ap = argparse.ArgumentParser()
    for name in ("k", "R", "side_max"):
        ap.add_argument(name, type=int)
    ap.add_argument("--cap", type=int, default=10 ** 6)
    ap.add_argument("--triangles", action="store_true", help="allow triangles")
    args = ap.parse_args()
    k, R = args.k, args.R
    classes = {}
    tree = render(tree_code(k)) if len(tree_code(k)) == R else None
    tree_cert = certificate(tree, k) if tree else None
    for a, b, N, reason in cubes(k, R, args.side_max):
        if N is None:
            print(f"cube {a} {b} excluded by {reason}", flush=True)
            continue
        t0 = time.time()
        cnf, pool = build(k, R, N, a, b, not args.triangles, args.side_max)
        zo = [(pool.id(("z", r, c)), pool.id(("o", r, c))) for r in range(R) for c in range(N)]
        raw, new = 0, 0
        with Solver(name="cadical195", bootstrap_with=cnf.clauses) as s:
            while raw < args.cap and s.solve():
                true = {lit for lit in s.get_model() if lit > 0}
                words = ["".join("0" if pool.id(("z", r, c)) in true else "1" if pool.id(("o", r, c)) in true
                                 else "*" for c in range(N)) for r in range(R)]
                check(words, k, args.triangles)
                raw += 1
                cert = certificate(words, k)
                if cert not in classes:
                    classes[cert] = (words, (a, b))
                    new += 1
                s.add_clause([-z if z in true else -o if o in true else z for z, o in zo]
                             + [o for z, o in zo if z not in true and o not in true])
        print(f"cube {a} {b} N={N}: {raw} solutions, {new} new classes, {time.time() - t0:.1f}s"
              + (" CAPPED" if raw >= args.cap else ""), flush=True)
    kind = "neighbourly" if args.triangles else "triangle-free neighbourly"
    print(f"{len(classes)} classes of {kind} {k}-codes with {R} words")
    for cert, (words, cube) in classes.items():
        cols, private = profile(words, k)
        print(f"class first seen in cube {cube}; tree code: {cert == tree_cert}")
        print("  columns (larger side, smaller side, stars):", cols)
        print("  private bits per word:", private)
        for w in words:
            print("  " + w)


if __name__ == "__main__":
    main()
