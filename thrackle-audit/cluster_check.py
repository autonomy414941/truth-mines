"""Brute-force check of cluster_width + anatomy of width-3 instances in w7 core."""
import itertools, json, random, sys
sys.path.insert(0, "/tmp/thr/thrackle-audit"); sys.path.insert(0, "/tmp/thr/thrackle-audit/upstream")
import thrackle_encoder as te
from collections import Counter

def cw_fast(L, big, k):
    if len(L) <= 1: return 0
    gaps = [L[j+1]-L[j] for j in range(len(L)-1)] + [big - L[-1] + L[0]]
    best = big
    for seps in itertools.combinations(range(len(gaps)), min(k, len(gaps))):
        seps = sorted(seps); spans = []
        for t in range(len(seps)):
            a = seps[t]; b = seps[(t+1) % len(seps)]; s = 0; j = (a+1) % len(gaps)
            while j != b:
                s += gaps[j]; j = (j+1) % len(gaps)
            spans.append(s)
        best = min(best, max(spans) if spans else 0)
    return best

def cw_brute(L, big, k):
    # assign each point to one of k arcs: try all ways to choose k arc-starts among points,
    # arcs = [start, next_start) cyclically; span of arc = last point - first point along arc
    if len(L) <= k: return 0
    best = big
    for starts in itertools.combinations(range(len(L)), k):
        spans = []
        ok = True
        for t in range(k):
            a = starts[t]; b = starts[(t+1) % k]
            pts = []
            j = a
            while True:
                pts.append(L[j])
                if j == (b-1) % len(L): break
                j = (j+1) % len(L)
            span = sum((pts[(i+1) % len(pts)] - pts[i]) % big for i in range(len(pts)-1)) if len(pts) > 1 else 0
            spans.append(span)
        best = min(best, max(spans))
    return best

random.seed(1)
bad = 0
for _ in range(3000):
    big = random.choice([8, 10, 12, 14, 16])
    L = sorted(random.sample(range(big), random.choice([2, 3, 4])))
    for k in (1, 2):
        if cw_fast(L, big, k) != cw_brute(L, big, k):
            bad += 1; print("MISMATCH", L, big, k, cw_fast(L, big, k), cw_brute(L, big, k))
print("mismatches:", bad)

# anatomy of w7 core width-3 instances
spec = ("DB", 6, 12, 0)
n, edges = te.build_graph_from_spec(spec)
insts = []
for quad in itertools.combinations(range(len(edges)), 4):
    vs = set()
    for e in quad: vs.add(edges[e][0]); vs.add(edges[e][1])
    if len(vs) == 8: insts.append(quad)
data = json.load(open("/tmp/thr/thrackle-audit/results/turn2/DB_6_12_0_w7.corepairs.json"))
used = sorted(set(i for i, c in data["pairs"]))
big = 12
shapes = Counter(); hubdist = Counter()
for i in used:
    L = sorted(e for e in insts[i] if e < big)
    S = sorted(e - big for e in insts[i] if e >= big)
    if cw_fast(L, big, 2) == 3:
        gaps = tuple(sorted([L[j+1]-L[j] for j in range(len(L)-1)] + [big - L[-1] + L[0]]))
        shapes[(f"{len(L)}L{len(S)}S", gaps)] += 1
    for e in L:
        hubdist[min(e+1, big-e)] += 1
print("width-3 shapes:", shapes.most_common(15))
print("L-edge hub-distance distribution over core instances:", dict(sorted(hubdist.items())))
