"""export.py DIR [DIR...] > summary: writes tree.txt and leaves.txt (in the first DIR) from cnc.py logs.
tree.txt: "n d c_1..c_d m k_1..k_m" per split node; leaves.txt: the cubes closed by the solver, "lits 0"."""
import sys, json
K = 4 if len(sys.argv) < 2 else int(__import__("os").environ.get("K", "4"))
seen = set(); tree = []; leaves = []; openc = {}
ev = [json.loads(l) for d in sys.argv[1:] for l in open(d + "/log.jsonl")]
for e in ev:
    t = tuple(e["cube"])
    if t in seen: continue
    seen.add(t)
    if e["ev"] == "unsat": leaves.append(t)
    elif e["ev"] == "split":
        ks = [(c[-1] - 1) % K for c in e["children"]]
        assert all((c[-1] - 1) // K + 1 == e["n"] and tuple(c[:-1]) == t for c in e["children"])
        tree.append((e["n"], t, ks))
        for c in e["children"]: openc[tuple(c)] = 1
    elif e["ev"] == "dead": tree.append((1, t, []))  # refuted by unit propagation: any number, no child kept
with open(sys.argv[1] + "/tree.txt", "w") as f:
    for n, t, ks in tree: f.write("%d %d %s %d %s\n" % (n, len(t), " ".join(map(str, t)), len(ks), " ".join(map(str, ks))))
with open(sys.argv[1] + "/leaves.txt", "w") as f:
    for t in leaves: f.write(" ".join(map(str, t)) + " 0\n")
print("split nodes", len(tree), "leaves", len(leaves), "open", sum(1 for c in openc if c not in seen))
