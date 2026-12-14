"""Classify the triangle-free neighbourly k-codes with R words up to equivalence.

With --triangles it classifies all neighbourly k-codes with R words instead; side_max must
then bound the sides by M_(k-1), the largest neighbourly (k-1)-code, not by T_(k-1).

Equivalence: permuting words, permuting positions, and swapping 0 and 1 at a
position.  Every cube (a, b) of largest_column_cubes.py is enumerated with
blocking clauses, each solution is padded with private positions, and the
classes are told apart by an exact canonical labeling of the coloured word/position graph.

    python classify_largest.py k R side_max [--cap C] [--triangles]
"""
import argparse
import collections
import itertools
import time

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


def _canonical_graph_form(nv, adj, init_cells):
    """Exact canonical form of an undirected vertex-coloured graph via individualization-refinement."""
    adj_lists = [tuple(sorted(adj[v])) for v in range(nv)]

    def refine(partition):
        cells = [list(c) for c in partition]
        color = [0] * nv
        while True:
            for idx, cell in enumerate(cells):
                for v in cell:
                    color[v] = idx
            next_cells = []
            changed = False
            for cell in cells:
                if len(cell) == 1:
                    next_cells.append(cell)
                    continue
                buckets = {}
                for v in cell:
                    sig = tuple(sorted(color[u] for u in adj_lists[v]))
                    buckets.setdefault(sig, []).append(v)
                if len(buckets) > 1:
                    changed = True
                    for sig in sorted(buckets):
                        next_cells.append(buckets[sig])
                else:
                    next_cells.append(cell)
            cells = next_cells
            if not changed:
                return cells

    best_form = None
    best_order = None
    autos = []

    def search(partition, fixed_prefix):
        nonlocal best_form, best_order
        cells = refine(partition)
        target_idx = None
        target_len = nv + 1
        for i, cell in enumerate(cells):
            if 1 < len(cell) < target_len:
                target_idx = i
                target_len = len(cell)
        if target_idx is None:
            order = [cell[0] for cell in cells]
            rank = [0] * nv
            for i, v in enumerate(order):
                rank[v] = i
            form = tuple(tuple(sorted(rank[u] for u in adj_lists[v])) for v in order)
            if best_form is None or form < best_form:
                best_form = form
                best_order = order
            elif form == best_form:
                perm = [0] * nv
                for a, b in zip(best_order, order):
                    perm[a] = b
                autos.append(perm)
            return

        target = cells[target_idx]
        explored = set()
        for v in target:
            if explored and autos:
                stab = [g for g in autos if all(g[x] == x for x in fixed_prefix)]
                if stab:
                    seen = set(explored)
                    queue = list(explored)
                    while queue:
                        cur = queue.pop()
                        for g in stab:
                            nxt = g[cur]
                            if nxt not in seen:
                                seen.add(nxt)
                                queue.append(nxt)
                    if v in seen:
                        continue
            explored.add(v)
            rest = [u for u in target if u != v]
            new_part = cells[:target_idx] + [[v], rest] + cells[target_idx + 1:]
            search(new_part, fixed_prefix + (v,))

    search(init_cells, ())
    return best_form


def certificate(words, k):
    private, cols = columns_of(words, k)
    R = len(words)
    adj = [set() for _ in range(R + 3 * len(cols))]
    # vertices: words 0..R-1, then per column: column node, side 0, side 1
    for i, (z, o) in enumerate(cols):
        c, s0, s1 = R + 3 * i, R + 3 * i + 1, R + 3 * i + 2
        for u, v in ((c, s0), (c, s1)):
            adj[u].add(v)
            adj[v].add(u)
        for r in z:
            adj[s0].add(r)
            adj[r].add(s0)
        for r in o:
            adj[s1].add(r)
            adj[r].add(s1)
    nv = R + 3 * len(cols)
    groups = collections.defaultdict(set)
    for r in range(R):
        groups[("w", private[r])].add(r)
    for i in range(len(cols)):
        groups[("c",)].add(R + 3 * i)
        groups[("s",)] |= {R + 3 * i + 1, R + 3 * i + 2}
    keys = sorted(groups)
    init_cells = [sorted(groups[key]) for key in keys]
    return (tuple(keys), tuple(len(groups[key]) for key in keys), _canonical_graph_form(nv, adj, init_cells))


def profile(words, k):
    """Sorted (larger side, smaller side, stars) of every shared column, and private counts."""
    private, cols = columns_of(words, k)
    R = len(words)
    return sorted(((max(len(z), len(o)), min(len(z), len(o)), R - len(z) - len(o)) for z, o in cols),
                  reverse=True), sorted(private, reverse=True)


def check(words, k, triangles=False):
    if not all(sum(ch != "*" for ch in w) <= k for w in words):
        raise RuntimeError(f"word weight exceeds k={k}")
    for u, v in itertools.combinations(words, 2):
        if sum({a, b} == {"0", "1"} for a, b in zip(u, v)) != 1:
            raise RuntimeError("pair does not conflict in exactly one column")
    for u, v, w in ([] if triangles else itertools.combinations(words, 3)):
        if sum(a == b == c != "*" for a, b, c in zip(u, v, w)) > k - 3:
            raise RuntimeError("triangle detected in triangle-free code")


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
