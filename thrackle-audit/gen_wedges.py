import hashlib, os, sys
sys.path.insert(0, "/tmp/thr/ctc")
from thrackle import graphs
from thrackle.formula import formula, dimacs

outdir = "/tmp/thr/run/wedges"
os.makedirs(outdir, exist_ok=True)
for p, q in [(6, 12), (8, 10), (6, 14), (8, 12), (10, 10)]:
    n, edges, rots = graphs.figure_eight(p, q)
    for k, rot in enumerate(rots):
        tag = f"wedge_{p}_{q}_rot{k}"
        cnf, _, _ = formula(n, edges, rot)
        text = dimacs(cnf).encode()
        path = os.path.join(outdir, tag + ".cnf")
        with open(path, "wb") as f:
            f.write(text)
        print(tag, "nv", cnf.nv, "nc", len(cnf.clauses), "sha", hashlib.sha256(text).hexdigest(), flush=True)
