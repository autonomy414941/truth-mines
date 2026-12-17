"""Exhaustive independent verification of all 11 4-edge template laws.

Enumerates every pattern (orders x signs x vrots) per template, classifies
with the INDEPENDENT genus evaluator (audit_diff.my_genus), compares good
counts against the regenerated-laws log, and checks exhaustively that every
genus-0 (good) state satisfies every template clause (soundness). Bad-state
blocking (completeness) checked exhaustively when cheap, else sampled.
"""
import itertools, json, sys, random
import os as _os; _here=_os.path.dirname(_os.path.abspath(__file__)); sys.path.insert(0,_here); sys.path.insert(0,_os.path.join(_here,"upstream"))
import thrackle_encoder as te
from audit_diff import my_genus, to_model_set
from extract_4edge_laws import TEMPLATES

EXPECTED_GOOD = {  # from regeneration log (their evaluator)
    "star_K14": 6, "C4": 0, "paw": 2, "fork": 8, "P5": 6, "C3_K2": 12,
    "K13_K2": 48, "P4_K2": 80, "P3_P3": 52, "P3_2K2": 928, "4K2": 16128,
}

def clause_bits(clauses):
    out = []
    for cl in clauses:
        bits = 0; req = 0
        for lit in cl:
            bits |= 1 << (abs(lit) - 1)
            if lit < 0:
                req |= 1 << (abs(lit) - 1)
        out.append((bits, req))
    return out

def main():
    laws = json.load(open(_os.path.join(_here,"upstream","laws_4edge.json")))
    rng = random.Random(7)
    ok = True
    for name, (n, edges) in TEMPLATES.items():
        model = te.BaseThrackleModel(n, edges, use_symmetry=False)
        m = len(edges)
        per_edge = [list(itertools.permutations(model.nonadj_sorted[e])) for e in range(m)]
        vrot_verts = [v for v in range(n) if len(model.adj_v[v]) >= 3]
        vrot_perms = []
        for v in vrot_verts:
            ref = model.adj_v[v][0]
            rest = model.adj_v[v][1:]
            vrot_perms.append([[ref] + list(p) for p in itertools.permutations(rest)])
        if not vrot_perms:
            vrot_perms = [[None]]
        cb = clause_bits(laws[name]["clauses"])
        good = 0; bad = 0; sound_viol = 0
        bad_masks = []
        for eo in itertools.product(*per_edge):
            orders = {e: list(eo[e]) for e in range(m)}
            for vo in itertools.product(*vrot_perms):
                vrots = {}
                if vo[0] is not None:
                    for idx, v in enumerate(vrot_verts):
                        vrots[v] = vo[idx]
                for sm in range(1 << len(model.cross_pairs)):
                    signs = {(i, j): (1 if (sm >> t) & 1 else -1)
                             for t, (i, j) in enumerate(model.cross_pairs)}
                    g = my_genus(n, edges, orders, signs, vrots)[0]
                    ms = to_model_set(model, orders, signs, vrots)
                    mask = 0
                    for v in ms:
                        mask |= 1 << (v - 1)
                    if g == 0:
                        good += 1
                        for bits, req in cb:
                            if (mask & bits) == req:
                                sound_viol += 1
                                break
                    else:
                        bad += 1
                        if len(bad_masks) < 4000:
                            bad_masks.append(mask)
        # completeness on sampled bad masks
        unblocked = 0
        for mask in bad_masks:
            if all((mask & bits) != req for bits, req in cb):
                unblocked += 1
        match = (good == EXPECTED_GOOD[name])
        ok = ok and match and sound_viol == 0 and unblocked == 0
        print(f"{name:10s}: my_good={good} expected={EXPECTED_GOOD[name]} match={match} "
              f"bad={bad} soundness_violations={sound_viol} unblocked_bad(sample<={len(bad_masks)})={unblocked}",
              flush=True)
    print("ALL OK" if ok else "PROBLEMS FOUND")

if __name__ == "__main__":
    main()
