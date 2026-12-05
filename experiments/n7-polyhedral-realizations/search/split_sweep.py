"""Solve `verify.immersion_cnf` for the 11-vertex triangulations of N7 made by splitting one vertex of a 10-vertex
one, one split per orbit of the automorphism group of the 10-vertex class. Prints one JSON line per split; "class" is
the position of the class among the sorted canonical forms, which is also its entry number in Lutz's list.

Usage: split_sweep.py [--jobs N] [--timeout SECONDS] [--minutes M] > splits.jsonl

A split of vertex v at the link vertices a and b replaces v by two vertices joined by an edge: one keeps the
triangles of the star of v on one side of a and b, the other (the new vertex 10) those on the other side, and the
triangles {v, 10, a} and {v, 10, b} join them. The result has 11 vertices and 48 edges and is again a triangulation
of N7. Needs cadical on PATH.
"""
import argparse
import concurrent.futures
import itertools
import json
import os
import random
import subprocess
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import verify  # noqa: E402


def link_ring(triangles, v):
    """The neighbours of v in cyclic order around v."""
    pairs = [tuple(x for x in t if x != v) for t in triangles if v in t]
    nxt = {}
    for a, b in pairs:
        nxt.setdefault(a, []).append(b)
        nxt.setdefault(b, []).append(a)
    start = min(nxt)
    ring, prev = [start], None
    while True:
        cur = ring[-1]
        step = next(x for x in sorted(nxt[cur]) if x != prev)
        if step == start:
            return ring
        ring.append(step)
        prev = cur


def automorphisms(triangles):
    """All vertex permutations (as dicts) that map the triangulation onto itself."""
    et = verify.edge_triangles(triangles)
    target = set(triangles)
    base = triangles[0]
    out = []
    for t in triangles:
        for image in itertools.permutations(t):
            m = dict(zip(base, image))
            stack, visited = [base], {base}
            ok = True
            while stack and ok:
                s = stack.pop()
                for e in itertools.combinations(s, 2):
                    other = [u for u in et[e] if u != s][0]
                    z = next(x for x in other if x not in e)
                    image_edge = tuple(sorted(m[x] for x in e))
                    image_s = tuple(sorted(m[x] for x in s))
                    candidates = [u for u in et.get(image_edge, ()) if u != image_s]
                    if len(candidates) != 1:
                        ok = False
                        break
                    w = next(x for x in candidates[0] if x not in image_edge)
                    if z in m:
                        if m[z] != w:
                            ok = False
                            break
                    elif w in m.values():
                        ok = False
                        break
                    else:
                        m[z] = w
                    if other not in visited:
                        visited.add(other)
                        stack.append(other)
            if ok and len(m) == verify.vertex_count(triangles) and set(verify.relabel(triangles, m)) == target:
                out.append(m)
    return out


def split(triangles, v, a, b):
    ring = link_ring(triangles, v)
    i, j = sorted((ring.index(a), ring.index(b)))
    k, new = len(ring), verify.vertex_count(triangles)
    keep = {tuple(sorted((v, ring[m], ring[(m + 1) % k]))) for m in range(i, j)}
    out = [t if v not in t or t in keep else tuple(sorted(x if x != v else new for x in t)) for t in triangles]
    out += [tuple(sorted((v, new, a))), tuple(sorted((v, new, b)))]
    return tuple(sorted(out))


def splits():
    """(class number, v, a, b, triangles) for one split in each orbit, over the 14 classes in sorted order."""
    for number, triangles in enumerate(sorted(verify.ten_vertex_classes()), 1):
        group = automorphisms(triangles)
        seen = set()
        for v in range(verify.vertex_count(triangles)):
            ring = link_ring(triangles, v)
            for a, b in itertools.combinations(ring, 2):
                gap = abs(ring.index(a) - ring.index(b))
                if gap < 2 or len(ring) - gap < 2:
                    continue
                key = (v, frozenset((a, b)))
                if key in seen:
                    continue
                seen.update((m[v], frozenset((m[a], m[b]))) for m in group)
                yield number, len(group), v, a, b, split(triangles, v, a, b)


def solve(job):
    number, order, v, a, b, triangles, timeout = job
    if verify.surface_problem(triangles) or verify.euler_characteristic(triangles) != -5 \
            or verify.is_orientable(triangles) or verify.vertex_count(triangles) != 11:
        raise RuntimeError(f"split {number} {v} {a} {b} is not an 11-vertex N7")
    nvars, clauses = verify.immersion_cnf(triangles)
    text = f"p cnf {nvars} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
    start = time.time()
    run = subprocess.run(["cadical", "-q", "-t", str(timeout)], input=text, capture_output=True, text=True)
    answer = {20: "UNSAT", 10: "SAT", 0: "UNKNOWN"}.get(run.returncode)
    if answer is None:
        raise RuntimeError(f"cadical exit {run.returncode}: {run.stderr.strip()[:200]}")
    return {"class": number, "automorphisms": order, "vertex": v, "at": [a, b], "answer": answer,
            "seconds": round(time.time() - start, 1), "triangles": [list(t) for t in triangles]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--minutes", type=float, default=0, help="stop after this many minutes (0: no limit)")
    args = parser.parse_args()
    jobs = [s + (args.timeout,) for s in splits()]
    random.Random(1).shuffle(jobs)
    print(json.dumps({"splits": len(jobs)}), file=sys.stderr, flush=True)
    start = time.time()
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        futures = [pool.submit(solve, job) for job in jobs]
        done = 0
        for future in concurrent.futures.as_completed(futures):
            print(json.dumps(future.result()), flush=True)
            done += 1
            if args.minutes and time.time() - start > 60 * args.minutes:
                for f in futures:
                    f.cancel()
                print(json.dumps({"stopped_after": done}), file=sys.stderr, flush=True)
                break


if __name__ == "__main__":
    main()
