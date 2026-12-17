"""Intersect a drat-trim core CNF with CEGAR learned pairs.

Usage: python core_pairs.py DB,6,8,0 <core.cnf> <learned.json> [seedfile]
Reports which (inst,cl) pairs survive in the core, plus analyze_pairs-style
composition/span stats restricted to core pairs. Seed clauses (raw DIMACS)
are counted separately since their (inst,cl) identity is not recorded.
"""
import itertools, json, sys, os
from collections import Counter
_here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _here); sys.path.insert(0, os.path.join(_here, "upstream"))
import thrackle_encoder as te

def read_cnf(path):
    cls = set()
    for line in open(path):
        if line.startswith(("c", "p")) or not line.strip():
            continue
        cls.add(tuple(sorted(int(x) for x in line.split() if x != "0")))
    return cls

def main():
    spec = tuple([sys.argv[1].split(",")[0]] + [int(x) for x in sys.argv[1].split(",")[1:]])
    core = read_cnf(sys.argv[2])
    pairs = json.load(open(sys.argv[3]))["pairs"]
    laws = json.load(open(os.path.join(_here, "upstream", "laws_4edge.json")))
    ts, _ = te.build_cube_model(spec, "single", None, laws)
    n, edges = te.build_graph_from_spec(spec)
    m = len(edges)
    insts = []
    for quad in itertools.combinations(range(m), 4):
        vs = set()
        for e in quad:
            vs.add(edges[e][0]); vs.add(edges[e][1])
        if len(vs) == 8:
            insts.append(quad)
    big = max(spec[1], spec[2])
    core_pairs = []
    for i, c in pairs:
        cl = tuple(sorted(ts.instantiate_4k2_clause(i, c)))
        if cl in core:
            core_pairs.append((i, c))
    seed_in_core = 0
    if len(sys.argv) > 4:
        for line in open(sys.argv[4]):
            toks = [int(x) for x in line.split() if x != "0"]
            if toks and tuple(sorted(toks)) in core:
                seed_in_core += 1
    used = sorted(set(i for i, c in core_pairs))
    comp = Counter(); spans = Counter(); far = []
    for i in used:
        quad = insts[i]
        comp["".join(sorted("L" if e < big else "S" for e in quad))] += 1
        L = sorted(e for e in quad if e < big)
        if len(L) >= 2:
            gaps = [L[j+1]-L[j] for j in range(len(L)-1)] + [big - L[-1] + L[0]]
            span = big - max(gaps)
            spans[span] += 1
            if span > 8:
                far.append((i, quad, span))
    print(f"spec={spec} core_clauses={len(core)} pairs={len(pairs)} core_pairs={len(core_pairs)} core_insts={len(used)} seed_in_core={seed_in_core}")
    print("composition:", dict(comp))
    print("long-arc spans:", dict(sorted(spans.items())))
    print("far instances (span>8):", far[:20], "..." if len(far) > 20 else "")
    print("core template clauses:", Counter(c for i, c in core_pairs).most_common(10))
    out = {"pairs": sorted([list(p) for p in core_pairs])}
    with open("/tmp/thr/core_pairs_out.json", "w") as f:
        json.dump(out, f)

if __name__ == "__main__":
    main()
