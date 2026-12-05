"""Search for integer points that give a polyhedral immersion of the SAT splits of split_sweep.py, by simulated
annealing with the compiled search/anneal.c, until a time limit.

Usage: realize_splits.py SPLITS.jsonl ANNEAL_BINARY [--jobs N] [--steps N] [--minutes M] > found.jsonl

Each round gives every SAT split one annealing run with a fresh seed. A run that ends with no crossing in any vertex
star is rounded to integers and kept only if `verify.immersion_problem` accepts the points; the first accepted
split is printed as {"class", "vertex", "at", "triangles", "points"} and the search stops.
"""
import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import verify  # noqa: E402


def to_integers(triangles, pts):
    for digits in range(2, 9):
        scale = 10 ** digits
        ints = [tuple(int(round(x * scale)) for x in p) for p in pts]
        if verify.immersion_problem(triangles, ints) is None:
            return ints
    return None


def attempt(job):
    record, binary, seed, steps = job
    triangles = tuple(tuple(t) for t in record["triangles"])
    text = f"{verify.vertex_count(triangles)} {len(triangles)}\n" + "".join(f"{a} {b} {c}\n" for a, b, c in triangles)
    run = subprocess.run([binary, str(seed), "1", str(steps)], input=text, capture_output=True, text=True)
    if run.returncode != 0:
        return None
    numbers = [float(x) for x in run.stdout.split()]
    ints = to_integers(triangles, [numbers[i:i + 3] for i in range(0, len(numbers), 3)])
    if ints is None:
        return None
    return {"class": record["class"], "vertex": record["vertex"], "at": record["at"],
            "triangles": record["triangles"], "points": [list(p) for p in ints]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("splits")
    parser.add_argument("binary")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--steps", type=int, default=2000000)
    parser.add_argument("--minutes", type=float, default=30)
    args = parser.parse_args()
    records = [r for r in map(json.loads, open(args.splits)) if r.get("answer") == "SAT"]
    print(json.dumps({"sat_splits": len(records)}), file=sys.stderr, flush=True)
    start = time.time()
    deadline = start + 60 * args.minutes
    seed = 0
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        while records and time.time() < deadline:
            jobs = []
            for r in records:
                seed += 1
                jobs.append((r, args.binary, seed, args.steps))
            for found in pool.map(attempt, jobs):
                if found is not None:
                    print(json.dumps(found), flush=True)
                    return 0
            print(json.dumps({"last_seed": seed, "minutes": round((time.time() - start) / 60, 1)}), file=sys.stderr,
                  flush=True)
    return 1


if __name__ == "__main__":
    sys.exit(main())
