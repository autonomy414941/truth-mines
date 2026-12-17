#!/usr/bin/env python3
"""Escalate non-SAT instances from farm JSONL files with large budgets.
Usage: escalate.py OUT.jsonl BUDGET_SECONDS FILE1.jsonl [FILE2...]
Reads records with status != SAT and 'edges', plus task files {id,n,edges}
from grow.py. Runs a heavy portfolio per tree in parallel."""
import json
import os
HERE=os.path.dirname(os.path.abspath(__file__))
import subprocess
import sys
import time
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from farm import run_solver, parse_result, diameter


def heavy(task):
    tid, n, edges, budget = task
    edges = [tuple(e) for e in edges]
    inp = f"{n}\n" + "\n".join(f"{u} {v}" for u, v in edges) + "\n"
    t0 = time.time()
    plan = []
    for sd in (202, 303, 404):
        plan.append((f'bt-restart{sd}', [os.path.join(HERE,'backtrack'), str(budget * 0.25), '0', str(sd)]))
    plan.append(('anneal-big', [os.path.join(HERE,'anneal'), str(budget * 0.3), '17']))
    plan.append(('bt-det-big', [os.path.join(HERE,'backtrack'), str(budget * 0.6), '2000000000']))
    status, solver, nodes = 'UNKNOWN', None, None
    for name, args in plan:
        if time.time() - t0 > budget * 1.6:
            break
        lines = run_solver(args, inp, float(args[1]) + 30)
        st, nd = parse_result(lines, n, edges)
        if nd is not None:
            nodes = nd
        if st in ('SAT', 'UNSAT', 'BADLABEL'):
            status, solver = st, name
            break
    rec = {'id': tid, 'n': n, 'status': status, 'solver': solver, 'nodes': nodes,
           'diam': diameter(n, edges), 'seconds': round(time.time() - t0, 2)}
    if status != 'SAT':
        rec['edges'] = edges
    return rec


def main():
    out_path = sys.argv[1]
    budget = float(sys.argv[2])
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    files = sys.argv[4:]
    tasks = []
    seen = set()
    for path in files:
        with open(path) as fh:
            for line in fh:
                line = line.strip()
                if not line:
                    continue
                r = json.loads(line)
                if 'edges' not in r:
                    continue
                if r.get('status') == 'SAT':
                    continue
                key = (r['n'], tuple(sorted(tuple(e) for e in r['edges'])))
                if key in seen:
                    continue
                seen.add(key)
                tasks.append((r['id'], r['n'], r['edges'], budget))
    print(f'escalating {len(tasks)} instances, budget {budget}s each', flush=True)
    counts = {}
    t0 = time.time()
    with open(out_path, 'a') as fh, Pool(workers) as pool:
        for i, rec in enumerate(pool.imap_unordered(heavy, tasks, chunksize=1)):
            fh.write(json.dumps(rec) + '\n')
            fh.flush()
            counts[rec['status']] = counts.get(rec['status'], 0) + 1
            print(f"[{time.time()-t0:7.1f}s] {i+1}/{len(tasks)} {counts} last={rec['id']} {rec['status']}", flush=True)
    print('DONE', counts)


if __name__ == '__main__':
    main()
