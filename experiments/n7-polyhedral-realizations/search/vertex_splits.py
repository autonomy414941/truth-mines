"""Split one vertex of a closed surface into two joined by a new edge (an edge expansion): the result has one more
vertex and the same genus.

Usage: vertex_splits.py LUTZ_LIST --sample N --seed S --cnf-dir DIR

Writes the embedding CNF of N random splits of random entries and prints one JSON line per split.
"""
import argparse
import json
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import surfaces  # noqa: E402


def split(surface, v, i, j):
    """Split v into v and a new vertex n: the triangles (v, ring[m], ring[m + 1]) with i <= m < j stay at v, the others
    move to n, and the triangles (v, n, ring[i]) and (v, n, ring[j]) join them."""
    ring = surfaces.link_cycles(surface)[v]
    k = len(ring)
    n = max(surfaces.vertices_of(surface)) + 1
    keep = {tuple(sorted((v, ring[m], ring[(m + 1) % k]))) for m in range(i, j)}
    out = [t if v not in t or t in keep else tuple(sorted(x if x != v else n for x in t)) for t in surface]
    out += [tuple(sorted((v, n, ring[i]))), tuple(sorted((v, n, ring[j])))]
    return tuple(sorted(out))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("lutz")
    parser.add_argument("--sample", type=int, default=50)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cnf-dir")
    args = parser.parse_args()
    entries = surfaces.parse_lutz(open(args.lutz).read())
    rng = random.Random(args.seed)
    done = 0
    while done < args.sample:
        e = rng.randrange(len(entries))
        surface = entries[e]
        v = rng.randrange(max(surfaces.vertices_of(surface)) + 1)
        k = len(surfaces.link_cycles(surface)[v])
        i, j = sorted(rng.sample(range(k), 2))
        if j - i < 2 or k - (j - i) < 2:
            continue
        new = split(surface, v, i, j)
        genus, b = surfaces.thickened_genus(new, new)
        if b != 0 or len(new) != len(surface) + 2:
            raise RuntimeError(f"bad split of entry {e + 1} at {v}, {i}, {j}")
        done += 1
        print(json.dumps({"entry": e + 1, "vertex": v, "cut": [i, j], "genus": genus, "triangles": new}))
        if args.cnf_dir:
            with open(os.path.join(args.cnf_dir, f"split-{done}.cnf"), "w") as f:
                f.write(surfaces.embedding_cnf(new))


if __name__ == "__main__":
    main()
