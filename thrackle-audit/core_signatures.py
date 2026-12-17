"""Gap-pattern signatures of core 4K2 instances across DB(6,2q) cores.

For each core instance: L-edges = positions on long cycle C_big, S-edges on
C_6. Signature = (composition, sorted cyclic gaps of L positions with the
largest gap replaced by '*', S positions relative to hub). The '*' abstracts
the gap that grows with q, testing whether cores reuse finitely many local
cluster shapes as q grows.
"""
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

def analyze(spec, path):
    data = json.load(open(path))
    pairs = data["pairs"]
    insts = instances(spec)
    big = max(spec[1], spec[2]); small = min(spec[1], spec[2])
    used = sorted(set(i for i, c in pairs))
    sigs = Counter(); biggaps = Counter(); maxgap_hist = Counter(); secondgap = Counter()
    for i in used:
        quad = insts[i]
        L = sorted(e for e in quad if e < big)
        S = sorted(e - big for e in quad if e >= big)
        comp = f"{len(L)}L{len(S)}S"
        if len(L) >= 2:
            gaps = [L[j+1]-L[j] for j in range(len(L)-1)] + [big - L[-1] + L[0]]
            gs = sorted(gaps)
            maxgap_hist[gs[-1]] += 1
            if len(gs) >= 2: secondgap[gs[-2]] += 1
            nb = sum(1 for g in gaps if g > 3)
            biggaps[nb] += 1
            # abstract signature: gaps with max replaced by *
            abst = tuple(sorted(gs[:-1])) + ("*",)
        elif len(L) == 1:
            abst = ("single", min(L[0]+1, big-L[0]))  # hub distance bucket
            biggaps[0] += 1
        else:
            abst = ("none",); biggaps[0] += 1
        sigs[(comp, abst, tuple(S))] += 1
    print(f"== {spec} {os.path.basename(path)}: pairs={len(pairs)} insts={len(used)} distinct_sigs={len(sigs)}")
    print("  #gaps>3 hist:", dict(sorted(biggaps.items())))
    print("  maxgap hist:", dict(sorted(maxgap_hist.items())))
    print("  2nd-max gap hist:", dict(sorted(secondgap.items())))
    print("  top sigs:", sigs.most_common(12))
    return set(sigs)

base = "/tmp/thr/thrackle-audit/results/turn2"
runs = [
    (("DB",6,8,0), f"{base}/DB_6_8_0_w2.corepairs.json"),
    (("DB",6,10,0), f"{base}/DB_6_10_0_w5.corepairs.json"),
    (("DB",6,10,0), f"{base}/DB_6_10_0_full.corepairs.json"),
    (("DB",6,12,0), f"{base}/DB_6_12_0_w7.corepairs.json"),
    (("DB",6,12,0), f"{base}/DB_6_12_0_full.corepairs.json"),
    (("DB",8,10,0), f"{base}/DB_8_10_0_full.corepairs.json"),
]
allsets = []
for spec, path in runs:
    allsets.append((spec, path, analyze(spec, path)))
print("\nSignature overlap DB(6,10,0)full vs DB(6,12,0)full:",
      len(allsets[2][2] & allsets[4][2]), "/", len(allsets[2][2]), len(allsets[4][2]))
print("Signature overlap DB(6,10,0)w5 vs DB(6,12,0)w7:",
      len(allsets[1][2] & allsets[3][2]), "/", len(allsets[1][2]), len(allsets[3][2]))
