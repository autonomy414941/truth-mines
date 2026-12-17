"""For a saved SAT model: count violated 4K2 instances by long-arc span,
and check all base (eager) clauses hold.
Usage: python model_violations.py DB,6,10,0 model.json
"""
import itertools, json, sys, os
from collections import Counter
_here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _here); sys.path.insert(0, os.path.join(_here, "upstream"))
import thrackle_encoder as te

def main():
    spec = tuple([sys.argv[1].split(",")[0]] + [int(x) for x in sys.argv[1].split(",")[1:]])
    raw = json.load(open(sys.argv[2]))
    vals = {int(k): bool(v) for k, v in raw.items()}
    laws = json.load(open(os.path.join(_here, "upstream", "laws_4edge.json")))
    ts, _ = te.build_cube_model(spec, "single", None, laws)
    bad_base = 0
    for cl in ts.clauses:
        if not any(vals.get(abs(l), False) == (l > 0) for l in cl):
            bad_base += 1
    n, edges = te.build_graph_from_spec(spec)
    big = max(spec[1], spec[2])
    insts = []
    for quad in itertools.combinations(range(len(edges)), 4):
        vs = set()
        for e in quad:
            vs.add(edges[e][0]); vs.add(edges[e][1])
        if len(vs) == 8:
            insts.append(quad)
    cl_bits = []
    for cl in ts.clauses_4k2_sorted:
        bits = req = 0
        for lit in cl:
            bits |= 1 << (abs(lit) - 1)
            if lit < 0: req |= 1 << (abs(lit) - 1)
        cl_bits.append((bits, req))
    viol = Counter(); tot = Counter()
    flat = ts.inst_4k2_flat; k = ts.k_4k2
    for inst in range(ts.n_4k2):
        quad = insts[inst]
        L = sorted(e for e in quad if e < big)
        if len(L) >= 2:
            gaps = [L[j+1]-L[j] for j in range(len(L)-1)] + [big - L[-1] + L[0]]
            span = big - max(gaps)
        else:
            span = 0
        tot[span] += 1
        base = inst * k; mask = 0
        for t in range(k):
            if vals.get(flat[base + t], False):
                mask |= 1 << t
        if any((mask & b) == r for b, r in cl_bits):
            viol[span] += 1
    print(f"spec={spec} violated_base={bad_base}/{len(ts.clauses)}")
    print("4K2 violated/total by span:", {s: f"{viol[s]}/{tot[s]}" for s in sorted(tot)})

if __name__ == "__main__":
    main()
