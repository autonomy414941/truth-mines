"""Decode a saved SAT model (cegar*.model.json) to a thrackle pattern and
evaluate its genus with the independent evaluator.
Usage: python3 decode_model.py DB,6,14,0 path/to/model.json
"""
import json, sys
import os as _os; _here=_os.path.dirname(_os.path.abspath(__file__)); sys.path.insert(0,_here); sys.path.insert(0,_os.path.join(_here,"upstream"))
import thrackle_encoder as te
from audit_diff import my_genus

def main():
    spec = tuple([sys.argv[1].split(",")[0]] + [int(x) for x in sys.argv[1].split(",")[1:]])
    model_path = sys.argv[2]
    raw = json.load(open(model_path))
    vals = {int(k): bool(v) for k, v in raw.items()}
    n, edges = te.build_graph_from_spec(spec)
    model = te.BaseThrackleModel(n, edges, use_symmetry=False)
    orders = {}
    for e in range(model.m):
        na = model.nonadj_sorted[e]
        def rank(f):
            r = 0
            for g in na:
                if g == f:
                    continue
                lit = model._lit_before(e, g, f)
                v = vals.get(abs(lit), False)
                if (lit > 0 and v) or (lit < 0 and not v):
                    r += 1
            return r
        orders[e] = sorted(na, key=lambda f: (rank(f), f))
    signs = {}
    for (i, j), vid in model.sign_var.items():
        signs[(i, j)] = -1 if vals.get(vid, False) else 1  # their True = my -1
    vrots = {}
    for v in range(n):
        inc = model.adj_v[v]
        if len(inc) >= 3:
            ref = inc[0]
            rest = inc[1:]
            def rrank(x, v=v, rest=rest):
                r = 0
                for y in rest:
                    if y == x:
                        continue
                    lit = model.vrot_var[(v, y, x)] if y < x else -model.vrot_var[(v, x, y)]
                    vv = vals.get(abs(lit), False)
                    if (lit > 0 and vv) or (lit < 0 and not vv):
                        r += 1
                return r
            vrots[v] = [ref] + sorted(rest, key=lambda x: (rrank(x), x))
    g, V, E, F, c = my_genus(n, edges, orders, signs, vrots)
    print(f"spec={spec} genus={g} V={V} E={E} F={F} components={c}")
    print("orders:", orders)
    print("signs:", signs)
    print("vrots:", vrots)
    if g == 0:
        print("*** GENUS 0: THRACKLE DRAWING FOUND (verify meticulously!) ***")

if __name__ == "__main__":
    main()
