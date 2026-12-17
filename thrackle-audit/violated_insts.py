"""List the exact 4K2 instances violated by a survivor model, with gap patterns."""
import itertools, json, sys, os
sys.path.insert(0, "/tmp/thr/thrackle-audit"); sys.path.insert(0, "/tmp/thr/thrackle-audit/upstream")
import thrackle_encoder as te

spec = tuple([sys.argv[1].split(",")[0]] + [int(x) for x in sys.argv[1].split(",")[1:]])
raw = json.load(open(sys.argv[2])); vals = {int(k): bool(v) for k, v in raw.items()}
laws = json.load(open("/tmp/thr/thrackle-audit/upstream/laws_4edge.json"))
ts, _ = te.build_cube_model(spec, "single", None, laws)
n, edges = te.build_graph_from_spec(spec); big = max(spec[1], spec[2])
insts = []
for quad in itertools.combinations(range(len(edges)), 4):
    vs = set()
    for e in quad: vs.add(edges[e][0]); vs.add(edges[e][1])
    if len(vs) == 8: insts.append(quad)
cl_bits = []
for cl in ts.clauses_4k2_sorted:
    bits = req = 0
    for lit in cl:
        bits |= 1 << (abs(lit) - 1)
        if lit < 0: req |= 1 << (abs(lit) - 1)
    cl_bits.append((bits, req))
flat = ts.inst_4k2_flat; k = ts.k_4k2
for inst in range(ts.n_4k2):
    base = inst * k; mask = 0
    for t in range(k):
        if vals.get(flat[base + t], False): mask |= 1 << t
    viol_cl = [ci for ci, (cb, cr) in enumerate(cl_bits) if (mask & cb) == cr]
    if viol_cl:
        quad = insts[inst]
        L = sorted(e for e in quad if e < big); S = sorted(e - big for e in quad if e >= big)
        gaps = tuple(sorted([L[j+1]-L[j] for j in range(len(L)-1)] + [big - L[-1] + L[0]])) if len(L) >= 2 else ()
        print(f"inst {inst}: quad={quad} L={L} S={S} gaps={gaps} nviol_clauses={len(viol_cl)} first={viol_cl[:4]}")
