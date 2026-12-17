"""End-to-end transfer soundness: genus-0 patterns of thrackleable graphs
(found/classified by the independent evaluator) must satisfy every clause
produced by FourEdgeCNFBuilder, including all lazy 4K2 instantiations.
Graphs include degree-3 and degree-4 vertices to exercise vrot/cyc transfer.
"""
import itertools, json, random, sys
import os as _os; _here=_os.path.dirname(_os.path.abspath(__file__)); sys.path.insert(0,_here); sys.path.insert(0,_os.path.join(_here,"upstream"))
import thrackle_encoder as te
from audit_diff import my_genus, to_model_set, random_pattern

LAWS = json.load(open(_os.path.join(_here,"upstream","laws_4edge.json")))

def assignment_values(builder, orders, signs, vrots):
    """Full truth assignment (dict var->bool) incl. auxiliary cyc vars."""
    ms = to_model_set(builder, orders, signs, vrots)
    val = {v: (v in ms) for v in range(1, builder.nvars + 1)}
    # cyc vars: z = ab XOR bc XOR ac over vrot comparisons in rest order
    def before(v, x, y):
        cyc = vrots[v]
        ref = builder.adj_v[v][0]
        r = cyc.index(ref)
        rest = cyc[r + 1:] + cyc[:r]
        return rest.index(x) < rest.index(y)
    for (v, a, b, c), z in builder.cyc_var.items():
        ab = before(v, a, b); bc = before(v, b, c); ac = before(v, a, c)
        val[z] = bool(ab ^ bc ^ ac)
    return val

def check_clauses(builder, val, extra_4k2=True):
    bad = []
    def litval(l):
        return val[l] if l > 0 else not val[-l]
    for idx, cl in enumerate(builder.clauses):
        if not any(litval(l) for l in cl):
            bad.append(("base", idx, cl))
            if len(bad) >= 3:
                return bad
    if extra_4k2:
        for inst in range(builder.n_4k2):
            for ci in range(len(builder.clauses_4k2_sorted)):
                cl = builder.instantiate_4k2_clause(inst, ci)
                if not any(litval(l) for l in cl):
                    bad.append(("4k2", (inst, ci), cl))
                    return bad
    return bad

def find_genus0_patterns(rng, n, edges, model, want=3, tries=30000):
    found = []
    for _ in range(tries):
        orders, signs, vrots = random_pattern(rng, n, edges, model)
        if my_genus(n, edges, orders, signs, vrots)[0] == 0:
            found.append((orders, signs, vrots))
            if len(found) >= want:
                break
    return found

def run(name, n, edges, rng, want=3):
    base = te.BaseThrackleModel(n, edges, use_symmetry=False)
    pats = find_genus0_patterns(rng, n, edges, base, want=want)
    builder = te.FourEdgeCNFBuilder(n, edges, LAWS, use_symmetry=False)
    print(f"{name}: genus0 patterns found={len(pats)} base_clauses={len(builder.clauses)} "
          f"n_4k2={builder.n_4k2} cyc_vars={len(builder.cyc_var)}", flush=True)
    bad_total = 0
    for t, (orders, signs, vrots) in enumerate(pats):
        val = assignment_values(builder, orders, signs, vrots)
        bad = check_clauses(builder, val)
        bad_total += len(bad)
        if bad:
            print(f"  pattern {t}: VIOLATED {bad[:2]}")
    print(f"  -> violated clauses total: {bad_total} (0 required)")
    return bad_total, len(pats)

def main():
    rng = random.Random(4242)
    total_bad = 0
    # cycles (degree 2): C5, C6, C7, C8
    for k in (5, 6, 7, 8):
        b, _ = run(f"C{k}", k, te.cycle_edges(k), rng, want=4 if k <= 6 else 2)
        total_bad += b
    # fork tree (degree-3 vertex): edges as in template
    total_bad += run("fork-tree", 5, [(0, 1), (0, 2), (0, 3), (3, 4)], rng, want=4)[0]
    # star K1,4 subdivided (degree-4 vertex): center 0, arms 0-1-5, 0-2-6, 0-3-7, 0-4-8
    star = [(0, 1), (1, 5), (0, 2), (2, 6), (0, 3), (3, 7), (0, 4), (4, 8)]
    total_bad += run("subdiv-star-K14", 9, star, rng, want=3)[0]
    # C5 with pendant path (degree-3 vertex): cycle 0-1-2-3-4-0 plus 0-5-6
    c5p = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6)]
    total_bad += run("C5+pendant2", 7, c5p, rng, want=3)[0]
    # C6 with pendant at two vertices (two degree-3 vertices)
    c6p = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (3, 7)]
    total_bad += run("C6+2pendants", 8, c6p, rng, want=2)[0]
    # theta(1,2,4)? m=7,n=6 => m>n non-thrackleable; use theta with tree tail instead:
    # two triangles sharing a vertex is non-thrackleable; use C3 with three pendants
    c3p = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)]
    total_bad += run("C3+3pendants", 6, c3p, rng, want=3)[0]
    print("TOTAL violated:", total_bad)

if __name__ == "__main__":
    main()
