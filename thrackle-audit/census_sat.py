"""SAT census of genus-0 thrackle maps of C_n using the (audited) 4-edge-law
encoder + independent genus filter. Enumerates all encoder models; lazy 4K2
clauses are added when violated; genus>0 models are assignment-blocked.
Cross-check: C6 must yield exactly the 16 maps of the brute-force census.
Usage: python3 census_sat.py n out.txt [max_models]
"""
import json, subprocess, sys, time
import os as _os; _here=_os.path.dirname(_os.path.abspath(__file__)); sys.path.insert(0,_here); sys.path.insert(0,_os.path.join(_here,"upstream"))
import thrackle_encoder as te
from audit_diff import my_genus
from audit_transfer import assignment_values

def solve(cnf_path):
    p = subprocess.run(["cadical", cnf_path], capture_output=True, text=True)
    out = p.stdout
    if "s SATISFIABLE" in out:
        vals = {}
        for line in out.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    v = int(tok)
                    if v:
                        vals[abs(v)] = v > 0
        return vals
    if "s UNSATISFIABLE" in out:
        return None
    raise RuntimeError(out[-1000:])

def decode(model, vals):
    orders = {}
    for e in range(model.m):
        na = model.nonadj_sorted[e]
        def rank(f, e=e, na=na):
            r = 0
            for g in na:
                if g != f:
                    lit = model._lit_before(e, g, f)
                    v = vals.get(abs(lit), False)
                    if (lit > 0 and v) or (lit < 0 and not v):
                        r += 1
            return r
        orders[e] = sorted(na, key=lambda f: (rank(f), f))
    signs = {(i, j): (-1 if vals.get(vid, False) else 1)
             for (i, j), vid in model.sign_var.items()}
    return orders, signs

def main():
    n = int(sys.argv[1]); outpath = sys.argv[2]
    max_models = int(sys.argv[3]) if len(sys.argv) > 3 else 2000000
    laws = json.load(open(_os.path.join(_here,"upstream","laws_4edge.json")))
    edges = te.cycle_edges(n)
    builder = te.FourEdgeCNFBuilder(n, edges, laws, use_symmetry=False)
    print(f"C{n}: nvars={builder.nvars} base={len(builder.clauses)} n_4k2={builder.n_4k2}", flush=True)
    extra = []          # permanent lazy 4K2 clauses
    blocks = []         # assignment blocking clauses
    good = []
    t0 = time.time()
    it = 0
    cnf = f"census_C{n}.cnf"
    while it < max_models:
        it += 1
        te.write_dimacs_cnf(cnf, builder.nvars, builder.clauses + extra + blocks)
        vals = solve(cnf)
        if vals is None:
            print(f"UNSAT at iter {it}: census complete. genus0={len(good)} "
                  f"extra4k2={len(extra)} blocks={len(blocks)} wall={time.time()-t0:.1f}s", flush=True)
            break
        orders, signs = decode(builder, vals)
        g, V, E, F, c = my_genus(n, edges, orders, signs, {})
        # check lazy 4K2 violations under full assignment
        full = assignment_values(builder, orders, signs, {})
        viol = []
        for inst in range(builder.n_4k2):
            for ci in range(len(builder.clauses_4k2_sorted)):
                cl = builder.instantiate_4k2_clause(inst, ci)
                if not any(full[abs(l)] if l > 0 else not full[abs(l)] for l in cl):
                    viol.append(cl)
                    break
        if viol:
            extra += viol
            continue
        if g == 0:
            sm = 0
            for t, (i, j) in enumerate(builder.cross_pairs):
                if signs[(i, j)] == 1:
                    sm |= 1 << t
            good.append((orders, sm))
            if len(good) % 200 == 0:
                print(f"  iter {it}: genus0={len(good)} wall={time.time()-t0:.1f}s", flush=True)
        # block this exact pattern (before+sign vars determine pattern for cycles)
        cube = []
        for vid in list(builder.before_var.values()) + list(builder.sign_var.values()):
            cube.append(-vid if vals.get(vid, False) else vid)
        blocks.append(cube)
    else:
        print(f"MODEL LIMIT {max_models} reached; genus0 so far={len(good)} (INCOMPLETE)", flush=True)
    with open(outpath, "w") as f:
        for orders, sm in good:
            f.write("orders:" + "".join(
                " [" + ",".join(map(str, orders[e])) + "]" for e in range(n)) + f" signs={sm}\n")
    print(f"wrote {len(good)} patterns to {outpath}")

if __name__ == "__main__":
    main()
