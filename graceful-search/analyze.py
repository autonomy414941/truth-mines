#!/usr/bin/env python3
"""Analyze farm JSONL results: status counts, node/time distributions,
hardest instances, and structural correlates of hardness."""
import json
import sys
from collections import Counter

paths = sys.argv[1:]
recs = []
for p in paths:
    with open(p) as fh:
        for line in fh:
            line = line.strip()
            if line:
                recs.append(json.loads(line))

print(f'total {len(recs)}')
print('status:', Counter(r['status'] for r in recs))
sat = [r for r in recs if r['status'] == 'SAT' and r.get('nodes') is not None]
if sat:
    ns = sorted(r['nodes'] for r in sat)
    import bisect
    for q in (0.5, 0.9, 0.99, 0.999, 1.0):
        print(f'nodes p{int(q*100)}: {ns[min(len(ns)-1, int(q*len(ns)))]}')
    hard = sorted(sat, key=lambda r: -r['nodes'])[:15]
    print('hardest SAT instances:')
    for r in hard:
        print(f"  {r['id']} n={r['n']} nodes={r['nodes']} diam={r['diam']} n3={r['n3']} n2={r['n2']} secs={r['seconds']}")
    # hardness by diameter bucket
    byd = {}
    for r in sat:
        byd.setdefault(r['diam'], []).append(r['nodes'])
    print('mean nodes by diameter:')
    for d in sorted(byd):
        v = byd[d]
        print(f'  diam={d:3d} count={len(v):7d} mean={sum(v)/len(v):12.0f} max={max(v)}')
bad = [r for r in recs if r['status'] != 'SAT']
for r in bad[:30]:
    print('NON-SAT:', json.dumps(r)[:400])
