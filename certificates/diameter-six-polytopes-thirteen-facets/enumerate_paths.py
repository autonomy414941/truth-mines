"""Enumerate the combinatorial types of end-disjoint facet paths F_0 .. F_k of d-sets on at most
n vertices, up to relabelling the vertices and reversing the path.

A sequence qualifies when consecutive d-sets differ by one pivot, d-sets at index distance >= 2
share at most d - 2 vertices (no further ridge, so they are distinct), and F_0, F_k are disjoint.
Every geodesic facet path between disjoint facets of a simplicial d-polytope with n vertices has
this form.

Canonical labelling of a sequence: the vertices of F_0 are numbered 0 .. d-1 in the order in which
they first leave; the other vertices are numbered d, d+1, ... in the order in which they first
enter. Two sequences that differ by a relabelling get the same canonical labelling, so a type is
the smaller of the canonical labellings of the path and of its reverse.

Usage: enumerate_paths.py d n k [out.txt]
Prints the number of types by (revisits m, drops l); writes one type per line: the facets as
space-separated comma lists.
"""
import sys


def canonical(facets, d):
    """Relabel a sequence of frozensets canonically; return tuple of sorted tuples."""
    first = facets[0]
    label = {}
    nxt_old = 0
    nxt_new = d
    for i in range(1, len(facets)):
        left = facets[i - 1] - facets[i]
        entered = facets[i] - facets[i - 1]
        (v,) = left
        (e,) = entered
        if v in first and v not in label:
            label[v] = nxt_old
            nxt_old += 1
        if e not in first and e not in label:
            label[e] = nxt_new
            nxt_new += 1
    return tuple(tuple(sorted(label[x] for x in F)) for F in facets)


def enumerate_types(d, n, k):
    types = set()
    F0 = frozenset(range(d))
    facets = [F0]

    def ok_new(F):
        # no ridge or repeat with facets at index distance >= 2
        for G in facets[:-1]:
            if len(F & G) >= d - 1:
                return False
        return True

    def dfs(step, nused, left_order):
        cur = facets[-1]
        if step == k:
            if not (cur & F0):
                t1 = canonical(facets, d)
                t2 = canonical(facets[::-1], d)
                types.add(min(t1, t2))
            return
        remaining = k - step
        # every vertex of F0 still in cur must leave in the remaining steps
        if len(cur & F0) > remaining:
            return
        for v in sorted(cur):
            if v in F0 and v not in left_order:
                # canonical order: first departures of F0 vertices in increasing label order
                if v != len(left_order):
                    continue
                new_order = left_order + (v,)
            else:
                new_order = left_order
            candidates = [x for x in range(nused) if x not in cur]
            if nused < n:
                candidates.append(nused)
            for e in candidates:
                F = (cur - {v}) | {e}
                if not ok_new(F):
                    continue
                facets.append(F)
                dfs(step + 1, max(nused, e + 1), new_order)
                facets.pop()

    dfs(0, d, ())
    return types


def stats(types, d, n, k):
    out = {}
    for t in types:
        used = len({x for F in t for x in F})
        m = d + k - used
        l = n - used
        out[m, l] = out.get((m, l), 0) + 1
    return out


def main():
    d, n, k = map(int, sys.argv[1:4])
    types = enumerate_types(d, n, k)
    for (m, l), c in sorted(stats(types, d, n, k).items()):
        print(f"d={d} n={n} k={k} m={m} l={l}: {c}")
    print(f"total {len(types)}")
    if len(sys.argv) > 4:
        with open(sys.argv[4], "w") as f:
            for t in sorted(types):
                f.write(" ".join(",".join(map(str, F)) for F in t) + "\n")


if __name__ == "__main__":
    main()
