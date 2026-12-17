"""Two-cluster width of core instances: min W s.t. L-edges fit in <=2 cyclic
arcs of span <= W each (span = covering arc length in edges, as in MAXSPAN:
arc covering positions p..q has span q-p). Also 1-cluster (= span)."""
import itertools, json, sys, os
from collections import Counter
sys.path.insert(0, "/tmp/thr/thrackle-audit"); sys.path.insert(0, "/tmp/thr/thrackle-audit/upstream")
import thrackle_encoder as te

def instances(spec):
    n, edges = te.build_graph_from_spec(spec)
    insts = []
    for quad in itertools.combinations(range(len(edges)), 4):
        vs = set()
        for e in quad:
            vs.add(edges[e][0]); vs.add(edges[e][1])
        if len(vs) == 8:
            insts.append(quad)
    return insts

def cluster_width(L, big, k):
    # L sorted positions on cycle of length big; cover with k arcs; return min max-span
    if len(L) <= 1: return 0
    # gaps between consecutive (cyclic)
    pts = L
    gaps = [pts[j+1]-pts[j] for j in range(len(pts)-1)] + [big - pts[-1] + pts[0]]
    # choose k separator gaps (indices into gaps); cluster spans = sums of gaps between separators... 
    # cluster containing points i..j (cyclic) has span = sum of internal gaps
    best = big
    idx = range(len(gaps))
    for seps in itertools.combinations(idx, min(k, len(gaps))):
        seps = sorted(seps)
        spans = []
        for t in range(len(seps)):
            a = seps[t]; b = seps[(t+1) % len(seps)]
            s = 0; j = (a+1) % len(gaps)
            while j != b:
                s += gaps[j]; j = (j+1) % len(gaps)
            spans.append(s)
        best = min(best, max(spans) if spans else 0)
    return best

def analyze(spec, path):
    data = json.load(open(path)); pairs = data["pairs"]
    insts = instances(spec); big = max(spec[1], spec[2])
    used = sorted(set(i for i, c in pairs))
    w1 = Counter(); w2 = Counter()
    for i in used:
        L = sorted(e for e in insts[i] if e < big)
        w1[cluster_width(L, big, 1)] += 1
        w2[cluster_width(L, big, 2)] += 1
    print(f"{spec} {os.path.basename(path)} insts={len(used)}")
    print("  1-cluster width:", dict(sorted(w1.items())), " max:", max(w1))
    print("  2-cluster width:", dict(sorted(w2.items())), " max:", max(w2))

base = "/tmp/thr/thrackle-audit/results/turn2"
for spec, f in [(("DB",6,8,0),"DB_6_8_0_w2"), (("DB",6,10,0),"DB_6_10_0_w5"),
                (("DB",6,10,0),"DB_6_10_0_full"), (("DB",6,12,0),"DB_6_12_0_w7"),
                (("DB",6,12,0),"DB_6_12_0_full"), (("DB",8,10,0),"DB_8_10_0_full")]:
    analyze(spec, f"{base}/{f}.corepairs.json")
