"""k-cluster profiles of verified cores: for each core, max over instances of
(min #clusters of width<=2 needed) and 3-cluster width."""
import itertools, json, sys, os
from collections import Counter
sys.path.insert(0, "/tmp/thr/thrackle-audit"); sys.path.insert(0, "/tmp/thr/thrackle-audit/upstream")
import thrackle_encoder as te

def instances(spec):
    n, edges = te.build_graph_from_spec(spec)
    insts = []
    for quad in itertools.combinations(range(len(edges)), 4):
        vs = set()
        for e in quad: vs.add(edges[e][0]); vs.add(edges[e][1])
        if len(vs) == 8: insts.append(quad)
    return insts

def cw(L, big, k):
    if len(L) <= 1: return 0
    gaps = [L[j+1]-L[j] for j in range(len(L)-1)] + [big - L[-1] + L[0]]
    best = big
    for seps in itertools.combinations(range(len(gaps)), min(k, len(gaps))):
        seps = sorted(seps); spans = []
        for t in range(len(seps)):
            a = seps[t]; b = seps[(t+1) % len(seps)]; s = 0; j = (a+1) % len(gaps)
            while j != b: s += gaps[j]; j = (j+1) % len(gaps)
            spans.append(s)
        best = min(best, max(spans) if spans else 0)
    return best

def min_clusters_width2(L, big):
    for k in (1, 2, 3, 4):
        if cw(L, big, k) <= 2: return k
    return 5

base = "/tmp/thr/thrackle-audit/results/turn2"
for spec, f in [(("DB",6,8,0),"DB_6_8_0_w2"), (("DB",6,10,0),"DB_6_10_0_w5"),
                (("DB",6,10,0),"DB_6_10_0_full"), (("DB",6,12,0),"DB_6_12_0_w7"),
                (("DB",6,12,0),"DB_6_12_0_full"), (("DB",8,10,0),"DB_8_10_0_full")]:
    data = json.load(open(f"{base}/{f}.corepairs.json"))
    insts = instances(spec); big = max(spec[1], spec[2])
    used = sorted(set(i for i, c in data["pairs"]))
    mc = Counter(); w3 = Counter()
    for i in used:
        L = sorted(e for e in insts[i] if e < big)
        mc[min_clusters_width2(L, big)] += 1
        w3[cw(L, big, 3)] += 1
    print(f"{spec} {f}: min#width<=2 clusters {dict(sorted(mc.items()))} | 3-cluster width {dict(sorted(w3.items()))}")
