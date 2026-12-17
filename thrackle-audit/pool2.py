"""Pool CEGAR learned pairs across cubes of the same graph -> seed clause file.
Usage: python3 pool2.py DB,6,14,0 seed_out.txt glob_of_learned_sofar_json...
Pairs are (inst, cl) indices into the builder's 4K2 tables (cube-independent).
"""
import glob, json, sys
import os as _os; _here=_os.path.dirname(_os.path.abspath(__file__)); sys.path.insert(0,_here); sys.path.insert(0,_os.path.join(_here,"upstream"))
import thrackle_encoder as te

def main():
    spec = tuple([sys.argv[1].split(",")[0]] + [int(x) for x in sys.argv[1].split(",")[1:]])
    out = sys.argv[2]
    files = []
    for pat in sys.argv[3:]:
        files += glob.glob(pat)
    pairs = set()
    seeded_raw = 0
    for f in files:
        d = json.load(open(f))
        for ii, ci in d["pairs"]:
            pairs.add((ii, ci))
        seeded_raw += d.get("seeded_clauses", 0)
    laws = json.load(open(_os.path.join(_here,"upstream","laws_4edge.json")))
    ts, _ = te.build_cube_model(spec, "single", None, laws)
    clauses = set()
    for ii, ci in sorted(pairs):
        clauses.add(tuple(ts.instantiate_4k2_clause(ii, ci)))
    with open(out, "w") as f:
        for cl in sorted(clauses):
            f.write(" ".join(map(str, cl)) + " 0\n")
    print(f"{spec}: pooled pairs={len(pairs)} from {len(files)} files -> {len(clauses)} clauses in {out}")

if __name__ == "__main__":
    main()
