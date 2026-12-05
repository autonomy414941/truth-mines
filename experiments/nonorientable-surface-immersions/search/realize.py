"""Search for integer points that give a polyhedral immersion of one entry of a Lutz list, by simulated annealing on
how far the points are from leaving the forbidden crossings of the vertex stars (Python standard library only).

Usage: realize.py LIST ENTRY [--seed S] [--restarts R] [--steps N] [--binary ANNEAL]

With --binary, the compiled search/anneal.c does the annealing and this script rounds and checks its points.

Prints a JSON object {"triangles": ..., "points": ...} when `verify.immersion_problem` accepts the points, and
nothing otherwise.
"""
import argparse
import gzip
import itertools
import json
import math
import os
import random
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import verify  # noqa: E402


def orient(p, q, r, s):
    ax, ay, az = q[0] - p[0], q[1] - p[1], q[2] - p[2]
    bx, by, bz = r[0] - p[0], r[1] - p[1], r[2] - p[2]
    cx, cy, cz = s[0] - p[0], s[1] - p[1], s[2] - p[2]
    return ax * (by * cz - bz * cy) - ay * (bx * cz - bz * cx) + az * (bx * cy - by * cx)


def crossing_constraints(triangles):
    """(five, edge) pairs: in an immersion the 5 points never have the Radon partition edge | rest."""
    out = set()
    n = verify.vertex_count(triangles)
    for v in range(n):
        star = sorted(tuple(x for x in t if x != v) for t in triangles if v in t)
        for (a, b), (c, d) in itertools.combinations(star, 2):
            if {a, b} & {c, d}:
                continue
            five = tuple(sorted((v, a, b, c, d)))
            out.add((five, (a, b)))
            out.add((five, (c, d)))
    return sorted(out)


def margin(dets, five, edge):
    """0 if the 5 points do not have the Radon partition edge | rest, else the smallest |lambda_i| over the sum of
    all |lambda_j|: how far the points are from leaving that partition."""
    lam = [(-1) ** i * dets[five[:i] + five[i + 1:]] for i in range(5)]
    first = [lam[i] for i, x in enumerate(five) if x in edge]
    rest = [lam[i] for i, x in enumerate(five) if x not in edge]
    if (first[0] > 0) != (first[1] > 0) or any((r > 0) == (first[0] > 0) for r in rest):
        return 0.0
    total = sum(abs(x) for x in lam)
    return min(abs(x) for x in lam) / total if total else 1.0


def anneal(triangles, rng, steps):
    n = verify.vertex_count(triangles)
    cons = crossing_constraints(triangles)
    quads = list(itertools.combinations(range(n), 4))
    quads_of = {v: [q for q in quads if v in q] for v in range(n)}
    cons_of = {v: [k for k, (five, _) in enumerate(cons) if v in five] for v in range(n)}
    pts = [[rng.uniform(-1, 1) for _ in range(3)] for _ in range(n)]
    dets = {q: orient(*(pts[x] for x in q)) for q in quads}
    cost_of = [margin(dets, *c) for c in cons]
    cost = sum(cost_of)
    temperature = 0.02
    for step in range(steps):
        if cost == 0:
            return pts
        v = rng.randrange(n)
        old = pts[v]
        scale = 0.2 * (1 - step / steps) + 0.005
        pts[v] = [x + rng.gauss(0, scale) for x in old]
        saved = {q: dets[q] for q in quads_of[v]}
        for q in quads_of[v]:
            dets[q] = orient(*(pts[x] for x in q))
        changes = [(k, margin(dets, *cons[k])) for k in cons_of[v]]
        delta = sum(new - cost_of[k] for k, new in changes)
        if delta <= 0 or rng.random() < math.exp(-delta / temperature):
            for k, new in changes:
                cost_of[k] = new
            cost = sum(cost_of)
        else:
            pts[v] = old
            dets.update(saved)
        temperature = max(1e-4, temperature * 0.99995)
    return pts if cost == 0 else None


def to_integers(triangles, pts):
    for digits in range(2, 9):
        scale = 10 ** digits
        ints = [tuple(int(round(x * scale)) for x in p) for p in pts]
        if verify.immersion_problem(triangles, ints) is None:
            return ints
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("list")
    parser.add_argument("entry", type=int)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--restarts", type=int, default=20)
    parser.add_argument("--steps", type=int, default=200000)
    parser.add_argument("--binary")
    args = parser.parse_args()
    opener = gzip.open if args.list.endswith(".gz") else open
    with opener(args.list, "rt") as f:
        triangles = verify.parse_lutz(f.read())[args.entry - 1]
    rng = random.Random(args.seed)
    for restart in range(args.restarts):
        if args.binary:
            text = f"{verify.vertex_count(triangles)} {len(triangles)}\n"
            text += "".join(f"{a} {b} {c}\n" for a, b, c in triangles)
            run = subprocess.run([args.binary, str(args.seed * 1000 + restart), "1", str(args.steps)], input=text,
                                 capture_output=True, text=True)
            numbers = [float(x) for x in run.stdout.split()] if run.returncode == 0 else []
            pts = [numbers[i:i + 3] for i in range(0, len(numbers), 3)] or None
        else:
            pts = anneal(triangles, rng, args.steps)
        if pts is None:
            continue
        ints = to_integers(triangles, pts)
        if ints is not None:
            print(json.dumps({"triangles": [list(t) for t in triangles], "points": [list(p) for p in ints]}))
            return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
