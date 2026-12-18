#!/usr/bin/env python3
"""SAT-based exact LNS repair for no-three-in-line states.
Usage: sat_repair.py statefile K seed cnf_out map_out
Then: cadical cnf_out > model.txt ; sat_repair.py --decode statefile map_out model.txt points_out
"""
import sys, random
from math import gcd
from itertools import combinations

def load_state(path):
    toks = open(path).read().split()
    if toks[0] == 'points':
        k, n = int(toks[1]), int(toks[2]); vals = list(map(int, toks[3:]))
        pts = [(vals[2*i], vals[2*i+1]) for i in range(k)]
        return n, pts
    n = int(toks[0]); vals = list(map(int, toks[1:]))
    p, q = vals[:n], vals[n:2*n]
    return n, [(i, p[i]) for i in range(n)] + [(i, q[i]) for i in range(n)]

def bad_triples(n, pts):
    trips = []
    for a, b, c in combinations(pts, 3):
        if (b[0]-a[0])*(c[1]-a[1]) == (b[1]-a[1])*(c[0]-a[0]):
            trips.append((a, b, c))
    return pts, trips

def gen(statefile, K, seed, cnf_out, map_out):
    rng = random.Random(seed)
    n, pts = load_state(statefile)
    pts, trips = bad_triples(n, pts)
    print(f" triples={len(trips)}", file=sys.stderr)
    if not trips:
        print("ALREADY SOLVED", file=sys.stderr); return 1
    # freed rows: all rows appearing in any bad triple (plus padding below)
    freed = set()
    for trip in trips:
        for cell in trip:
            freed.add(cell[0])
    rows = list(range(n)); rng.shuffle(rows)
    for r in rows:
        if len(freed) >= K: break
        freed.add(r)
    freed = sorted(freed)
    print(f" freed={len(freed)} rows: {freed}", file=sys.stderr)
    frozen = [(x, y) for (x, y) in pts if x not in freed]
    frozenset_ = set(frozen)
    colcount = [0]*n
    for _, y in frozen: colcount[y] += 1
    origcol = [0]*n
    for _, y in pts: origcol[y] += 1
    quota = {c: origcol[c]-colcount[c] for c in range(n) if origcol[c]-colcount[c] > 0}
    rowneed = {}
    for r in freed:
        rowneed[r] = sum(1 for (x, y) in pts if x == r)
    qcols = sorted(quota)
    # variables y[r][c] for r in freed, c in qcols
    var = {}
    nv = 0
    for r in freed:
        for c in qcols:
            nv += 1; var[(r, c)] = nv
    clauses = []
    # (a) each freed row exactly rowneed[r] (1 or 2)
    for r in freed:
        vs = [var[(r, c)] for c in qcols]
        if rowneed[r] == 2:
            for a, b, c in combinations(vs, 3):
                clauses.append([-a, -b, -c])
            for c in qcols:
                clauses.append([var[(r, cc)] for cc in qcols if cc != c])
        elif rowneed[r] == 1:
            clauses.append(vs[:])
            for a, b in combinations(vs, 2):
                clauses.append([-a, -b])
        else:
            for a in vs: clauses.append([-a])
    # (b) column quotas
    for c in qcols:
        vs = [var[(r, c)] for r in freed]
        qc = quota[c]
        if qc == 1:
            clauses.append(vs[:])
            for a, b in combinations(vs, 2):
                clauses.append([-a, -b])
        elif qc == 2:
            for a, b, d in combinations(vs, 3):
                clauses.append([-a, -b, -d])
            for r in freed:
                clauses.append([var[(rr, c)] for rr in freed if rr != r])
    # (c) triple forbids via line grouping over relevant cells
    cand = [(r, c) for r in freed for c in qcols]
    rel = frozen + cand
    isfrozen = [True]*len(frozen) + [False]*len(cand)
    lines = {}
    R = len(rel)
    for i in range(R):
        xi, yi = rel[i]
        seen_dirs = {}
        for j in range(R):
            if i == j: continue
            xj, yj = rel[j]
            dx, dy = xj-xi, yj-yi
            g = gcd(abs(dx), abs(dy)); ux, uy = dx//g, dy//g
            if ux < 0 or (ux == 0 and uy < 0): ux, uy = -ux, -uy
            if (ux, uy) in seen_dirs: continue
            seen_dirs[(ux, uy)] = True
            a, b = uy, -ux
            key = (a, b, a*xi + b*yi)
            s = lines.get(key)
            if s is None: lines[key] = s = set()
            s.add(i)
    nunit = npair = ntrip = 0
    for key, s in lines.items():
        if len(s) < 3: continue
        fz = [i for i in s if isfrozen[i]]
        cd = [i for i in s if not isfrozen[i]]
        if len(fz) >= 2:
            for i in cd:
                clauses.append([-var[rel[i]]]); nunit += 1
        elif len(fz) == 1:
            for i, j in combinations(cd, 2):
                clauses.append([-var[rel[i]], -var[rel[j]]]); npair += 1
        else:
            for i, j, k in combinations(cd, 3):
                clauses.append([-var[rel[i]], -var[rel[j]], -var[rel[k]]]); ntrip += 1
    print(f" vars={nv} clauses={len(clauses)} (unit={nunit} pair={npair} trip={ntrip})", file=sys.stderr)
    with open(cnf_out, 'w') as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    with open(map_out, 'w') as f:
        f.write(f"{n}\n")
        f.write("freed " + " ".join(map(str, freed)) + "\n")
        for (r, c), v in sorted(var.items(), key=lambda kv: kv[1]):
            f.write(f"{v} {r} {c}\n")
    return 0

def decode(statefile, mapfile, modelfile, out):
    n, allpts = load_state(statefile)
    lines = open(mapfile).read().splitlines()
    assert int(lines[0]) == n
    freed = set(map(int, lines[1].split()[1:]))
    vmap = {}
    for ln in lines[2:]:
        v, r, c = map(int, ln.split()); vmap[v] = (r, c)
    model = set()
    sat = False
    for ln in open(modelfile):
        if ln.startswith('s SATISFIABLE'): sat = True
        if ln.startswith('v '):
            for t in ln[2:].split():
                t = int(t)
                if t > 0: model.add(t)
    if not sat:
        print("NOT SAT", file=sys.stderr); return 2
    pts = [(x, y) for (x, y) in allpts if x not in freed]
    for v in model:
        pts.append(vmap[v])
    pts.sort()
    with open(out, 'w') as f:
        f.write(f"points {len(pts)} {n}\n")
        for x, y in pts: f.write(f"{x} {y}\n")
    print(f"decoded {len(pts)} points", file=sys.stderr)
    return 0

if __name__ == '__main__':
    if sys.argv[1] == '--decode':
        sys.exit(decode(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5]))
    sys.exit(gen(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]))
