"""Independent replay of the small-link/taint-count obstruction.

This omits the JavaScript corner-equivalence, co-series, parity, and marked
Pachner stages.  Success, assuming spherical links and mod-two H2=0 for the
input realization, excludes arbitrary closed combinatorial 3-manifold targets.
"""
import itertools
import json
import sys
from collections import Counter, defaultdict

src = sys.argv[1]
with open(src, encoding="utf-8") as file:
    if src.endswith(".json"):
        tets = [tuple(sorted(row)) for row in json.load(file)]
    else:
        tets = [tuple(sorted(map(int, line.split()))) for line in file if line.strip()]
assert tets and len(set(tets)) == len(tets)
assert all(len(set(tet)) == 4 for tet in tets)
deg = Counter(e for tet in tets for e in itertools.combinations(tet, 2))
ridge_mult = Counter(f for tet in tets for f in itertools.combinations(tet, 3))
assert all(n == 2 for n in ridge_mult.values())
faces = list(ridge_mult)
edges = [tuple(itertools.combinations(f, 2)) for f in faces]
# A mode consists of the tainted sides, its tags, and its moved old corners.
domains = []
for f, es in zip(faces, edges):
    short = [e for e in es if deg[e] <= 5]
    modes = []
    for tag in short if short else es:
        if len(short) >= 2:
            break
        modes.append((tuple(e for e in es if e != tag), (tag,), tag))
    if not short:
        modes.append((es, es, f))
    domains.append(modes)

def bridges(graph):
    stamp = {}
    bridge = set()
    def visit(x, prev):
        t = low = len(stamp)
        stamp[x] = t
        for y in graph[x]:
            if y == prev:
                continue
            if y not in stamp:
                n = visit(y, x)
                if n > t:
                    bridge.add(tuple(sorted((x, y))))
                low = min(low, n)
            else:
                low = min(low, stamp[y])
        return low
    for v in graph:
        if v not in stamp:
            visit(v, None)
    return bridge

def rank(es):
    p = {}
    def rep(v):
        path = []
        while v in p:
            path.append(v)
            v = p[v]
        for u in path:
            p[u] = v
        return v
    r = 0
    for a, b in es:
        a, b = rep(a), rep(b)
        if a == b:
            r += 1
        else:
            p[a] = b
    return r

rounds = []
while True:
    taint, tags = Counter(), Counter()
    graph = defaultdict(lambda: defaultdict(set))
    for f, modes in zip(faces, domains):
        touched = {e for t, _, _ in modes for e in t}
        tagging = {e for _, a, _ in modes for e in a}
        taint.update(touched)
        tags.update(tagging)
        for v in {v for _, _, a in modes for v in a}:
            a, b = (u for u in f if u != v)
            graph[v][a].add(b)
            graph[v][b].add(a)
    br = {v: bridges(g) for v, g in graph.items()}
    active = {v for v, g in graph.items() if sum(map(len, g.values())) > 2 * len(br[v])}
    removed = 0
    for i, (f, modes) in enumerate(zip(faces, domains)):
        keep = []
        for t, a, m in modes:
            if any(taint[e] < 4 for e in t):
                continue
            if any(taint[e] == 0 and tags[e] < 2 for e in a):
                continue
            if not set(f) <= active:
                continue
            if any(tuple(u for u in f if u != v) in br[v] for v in m):
                continue
            keep.append((t, a, m))
        removed += len(modes) - len(keep)
        domains[i] = keep
    r = rank(sorted(e for e in tags if taint[e] >= 4))
    rounds.append({"dirty_rank": r, "removed": removed})
    if not removed:
        break
print(json.dumps({"facets": len(tets), "rounds": rounds, "proves_unique": r == 0}))
if r:
    sys.exit(2)
