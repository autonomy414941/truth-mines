"""List the ways to remove k edge-connected triangles from a closed orientable surface so that what is left is
connected and its regular neighbourhood has one handle fewer.

Usage: handle_cuts.py SURFACES ENTRY K [--cnf-dir DIR]

SURFACES is a Lutz list or a file of whitespace-separated triples (one surface). Prints one JSON line per cut;
with --cnf-dir it also writes the embedding CNF of each remaining complex there.
"""
import argparse
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import surfaces  # noqa: E402


def neighbours(triangles):
    by_edge = {}
    for t in triangles:
        for e in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2])):
            by_edge.setdefault(e, []).append(t)
    return {t: sorted({u for e in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2])) for u in by_edge[e] if u != t})
            for t in triangles}


def connected_sets(triangles, k):
    """All edge-connected sets of k triangles."""
    nb = neighbours(triangles)
    level = {frozenset([t]) for t in triangles}
    for _ in range(k - 1):
        level = {group | {u} for group in level for t in group for u in nb[t] if u not in group}
    return level


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("surfaces")
    parser.add_argument("entry", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("--cnf-dir")
    args = parser.parse_args()
    text = open(args.surfaces).read()
    if "manifold" in text:
        surface = surfaces.parse_lutz(text)[args.entry - 1]
    else:
        surface = surfaces.parse_table(text)
    genus, b = surfaces.thickened_genus(surface, surface)
    if b:
        raise RuntimeError("the input is not a closed surface")
    count = 0
    for removed in sorted(sorted(r) for r in connected_sets(surface, args.k)):
        rest = tuple(t for t in surface if t not in set(removed))
        if len(surfaces.components(rest)) != 1:
            continue
        h, b = surfaces.thickened_genus(surface, rest)
        if h >= genus:
            continue
        count += 1
        record = {"entry": args.entry, "genus": genus, "removed": removed, "rest_genus": h, "boundary": b,
                  "rest_edges": len(surfaces.edges_of(rest))}
        print(json.dumps(record))
        if args.cnf_dir:
            name = f"e{args.entry}-k{args.k}-{count}.cnf"
            with open(os.path.join(args.cnf_dir, name), "w") as f:
                f.write(surfaces.embedding_cnf(rest))
    print(json.dumps({"entry": args.entry, "k": args.k, "cuts": count}), file=sys.stderr)


if __name__ == "__main__":
    main()
