"""Enumerate constructible rank-3 matroids level by level and look for disconnected realization spaces.

    python3 enumerate_constructible.py MAX_POINTS MAX_PARAMS OUT_DIR [WORKERS]

A construction starts from the frame e1, e2, e3, e1 + e2 + e3 and adds points that are intersections of two lines
of the matroid so far, free points on one line (one parameter) or free points in the plane (two parameters), with
at most MAX_PARAMS parameters in all.  The matroid of a construction is the set of brackets that vanish identically,
so incidences that a theorem such as Pappus' forces belong to it.  Level n holds one construction for each
isomorphism class of matroids with n points, and every child of every class is formed, so the levels contain every
matroid with at most MAX_POINTS points that such a construction produces.

Each class with parameters is tested (separate.py): with one parameter every interval of U is visited, which
decides connectedness; with more, certificates are sought where the GF(2) kernel is nonzero.  OUT_DIR receives
level-N.jsonl for every level but the last (one line per class with parameters, with its kernel dimension),
last-level-kernel.jsonl (the classes of the last level with a nonzero kernel), certificates.jsonl, and a line of
counts per level on standard output.  Classes of the last level are not kept in memory: their keys are hashed.
"""
import hashlib
import itertools
import json
import multiprocessing
import os
import sys
import zlib

import numpy as np
import pynauty

from constructions import Builder, det
from separate import Analysis, crossing_pairs, interval_pairs, kernel, sampled_pairs

CHUNK = 500


def line_sets(n, zero):
    """Every line spanned by two of the n points, as a frozenset, with two of its points."""
    out = {}
    for i, j in itertools.combinations(range(n), 2):
        line = frozenset({i, j} | {k for k in range(n) if k not in (i, j) and tuple(sorted((i, j, k))) in zero})
        out.setdefault(line, (i, j))
    return out


def canonical_key(n, zero, params):
    lines = [sorted(line) for line in line_sets(n, zero) if len(line) >= 3]
    adj = {i: [] for i in range(n)}
    for li, line in enumerate(lines):
        adj[n + li] = line
    coloring = [set(range(n)), set(range(n, n + len(lines)))] if lines else [set(range(n))]
    g = pynauty.Graph(n + len(lines), adjacency_dict=adj, vertex_coloring=coloring)
    return (params, len(lines), pynauty.certificate(g))


def children(item, max_params):
    steps, params = item
    b = Builder(max_params)
    for s in steps:
        if not b.add(s):
            raise RuntimeError("a stored construction no longer builds: %s" % (steps,))
    n = len(b.vecs)
    zero = {t for t in itertools.combinations(range(n), 3) if det(*(b.vecs[i] for i in t)) == 0}
    spans = list(line_sets(n, zero).items())
    cands = [("meet",) + r1 + r2 for (l1, r1), (l2, r2) in itertools.combinations(spans, 2) if not l1 & l2]
    if params + 1 <= max_params:
        cands += [("line",) + r for _, r in spans]
    if params + 2 <= max_params:
        cands.append(("plane",))
    out = []
    for step in cands:
        v = b.candidate(step)
        if v is None:
            continue
        new_zero = zero | {(i, j, n) for i, j in itertools.combinations(range(n), 2) if det(b.vecs[i], b.vecs[j], v) == 0}
        p = params + {"line": 1, "plane": 2}.get(step[0], 0)
        key = hashlib.blake2b(repr(canonical_key(n + 1, new_zero, p)).encode(), digest_size=16).digest()
        out.append((key, steps + [list(step)], p))
    return out


def analyze(item):
    steps, params = item
    a = Analysis([tuple(s) for s in steps])
    rng = np.random.default_rng(zlib.crc32(json.dumps(steps).encode()))
    if params == 1:
        return steps, params, None, interval_pairs(a)[:1]
    basis = kernel(a)
    found = []
    if basis:
        found = crossing_pairs(a, rng) or sampled_pairs(a, rng)
    return steps, params, len(basis), found[:1]


def main():
    max_points, max_params, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    os.makedirs(out, exist_ok=True)
    level = [([], 0)]
    # Worker memory grows by tens of kilobytes per analysis inside the libraries, so each worker is replaced after
    # a bounded number of tasks.
    with multiprocessing.Pool(workers, maxtasksperchild=100) as pool, \
            open(os.path.join(out, "certificates.jsonl"), "w") as certs:
        for n in range(5, max_points + 1):
            last = n == max_points
            stats = {"n": n, "children": 0, "classes": 0, "by_params": {}, "kernel_nonzero": 0, "disconnected": 0}
            seen, kept = set(), []
            name = "last-level-kernel.jsonl" if last else "level-%d.jsonl" % n
            with open(os.path.join(out, name), "w") as f:
                # Parents are processed in chunks so that memory holds one chunk of children besides the keys seen.
                for start in range(0, len(level), CHUNK):
                    new = []
                    for batch in pool.imap(lambda_children(max_params), level[start:start + CHUNK], chunksize=4):
                        for key, steps, p in batch:
                            stats["children"] += 1
                            if key not in seen:
                                seen.add(key)
                                new.append((steps, p))
                    stats["classes"] += len(new)
                    if not last:
                        kept += new
                    for steps, p, kdim, found in pool.imap_unordered(analyze, [x for x in new if x[1] > 0],
                                                                     chunksize=16):
                        stats["by_params"][p] = stats["by_params"].get(p, 0) + 1
                        stats["kernel_nonzero"] += bool(kdim)
                        if not last or kdim:
                            f.write(json.dumps({"steps": steps, "params": p, "kernel": kdim}) + "\n")
                        for p1, p2, reasons in found:
                            stats["disconnected"] += 1
                            certs.write(json.dumps({"n": n, "params": p, "steps": steps, "p1": [str(x) for x in p1],
                                                    "p2": [str(x) for x in p2], "reasons": reasons}) + "\n")
                            certs.flush()
                    if last and start // CHUNK % 20 == 0:
                        print(json.dumps(dict(stats, parents_done=min(start + CHUNK, len(level)),
                                              parents=len(level))), flush=True)
            level = sorted(kept, key=json.dumps)
            print(json.dumps(stats), flush=True)


class lambda_children:
    def __init__(self, max_params):
        self.max_params = max_params

    def __call__(self, item):
        return children(item, self.max_params)


if __name__ == "__main__":
    main()
