"""Every construction with at most two parameters on at most MAX_POINTS points, one per class, without hashing.

The steps and the class key are those of experiments/smallest-disconnected-realization-space/enumerate_constructible.py:
a class is the matroid of the construction (the brackets that vanish identically) up to isomorphism, together with
the number of parameters, and every child of every class is formed level by level.  Here classes are told apart by
the full canonical key, so no hash collision can merge two classes.  OUT_JSONL receives one line per class with
parameters; the counts per level go to standard output.
Usage: enumerate_classes.py MAX_POINTS WORKERS OUT_JSONL
"""
import collections
import itertools
import json
import multiprocessing
import os
import sys

sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "smallest-disconnected-realization-space"))
from constructions import Builder, det  # noqa: E402
from enumerate_constructible import canonical_key, line_sets  # noqa: E402

MAX_PARAMS = 2


def children(item):
    steps, params = item
    b = Builder(MAX_PARAMS)
    for s in steps:
        if not b.add(s):
            raise RuntimeError("a stored construction no longer builds: %s" % (steps,))
    n = len(b.vecs)
    zero = {t for t in itertools.combinations(range(n), 3) if det(*(b.vecs[i] for i in t)) == 0}
    spans = list(line_sets(n, zero).items())
    cands = [("meet",) + r1 + r2 for (l1, r1), (l2, r2) in itertools.combinations(spans, 2) if not l1 & l2]
    if params + 1 <= MAX_PARAMS:
        cands += [("line",) + r for _, r in spans]
    if params + 2 <= MAX_PARAMS:
        cands.append(("plane",))
    out = []
    for step in cands:
        v = b.candidate(step)
        if v is None:
            continue
        new_zero = zero | {(i, j, n) for i, j in itertools.combinations(range(n), 2) if det(b.vecs[i], b.vecs[j], v) == 0}
        p = params + {"line": 1, "plane": 2}.get(step[0], 0)
        out.append((canonical_key(n + 1, new_zero, p), steps + [list(step)], p))
    return out


def main():
    max_points, workers, out_path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    level = [([], 0)]
    with multiprocessing.Pool(workers, maxtasksperchild=100) as pool, open(out_path, "w") as out:
        for n in range(5, max_points + 1):
            seen, new = set(), []
            for batch in pool.imap(children, level, chunksize=4):
                for key, steps, p in batch:
                    if key not in seen:
                        seen.add(key)
                        new.append((steps, p))
            counts = collections.Counter(p for _, p in new)
            for steps, p in new:
                if p:
                    out.write(json.dumps({"steps": steps, "params": p}) + "\n")
            print(json.dumps({"points": n, "classes": len(new), "by_parameters": dict(sorted(counts.items()))}), flush=True)
            level = sorted(new, key=json.dumps)


if __name__ == "__main__":
    main()
