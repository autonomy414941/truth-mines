"""Solve `verify.immersion_cnf` for every entry of a Lutz list and print one JSON line per entry.

Usage: ten_vertex_sat.py LIST [--jobs N] [--timeout SECONDS] > results.jsonl

Each line has the entry number in the list, the answer (SAT, UNSAT, or UNKNOWN when the time limit ran out)
and, for SAT, the model as a string of + and - over the 4-subsets in itertools.combinations order. Needs cadical
on PATH.
"""
import argparse
import concurrent.futures
import gzip
import json
import os
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import verify  # noqa: E402


def solve(job):
    entry, triangles, timeout = job
    nvars, clauses = verify.immersion_cnf(triangles)
    text = f"p cnf {nvars} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
    run = subprocess.run(["cadical", "-q", "-t", str(timeout)], input=text, capture_output=True, text=True)
    if run.returncode == 20:
        return {"entry": entry, "answer": "UNSAT"}
    if run.returncode == 0:
        return {"entry": entry, "answer": "UNKNOWN"}
    if run.returncode != 10:
        raise RuntimeError(f"cadical exit {run.returncode} on entry {entry}: {run.stderr.strip()[:200]}")
    values = {}
    for line in run.stdout.splitlines():
        if line.startswith("v "):
            for x in line.split()[1:]:
                values[abs(int(x))] = int(x) > 0
    model = "".join("+" if values.get(k, False) else "-" for k in range(1, nvars + 1))
    return {"entry": entry, "answer": "SAT", "model": model}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("list")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args()
    opener = gzip.open if args.list.endswith(".gz") else open
    with opener(args.list, "rt") as f:
        entries = verify.parse_lutz(f.read())
    jobs = [(k + 1, t, args.timeout) for k, t in enumerate(entries)]
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        for result in pool.map(solve, jobs, chunksize=4):
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
