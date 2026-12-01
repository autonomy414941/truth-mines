"""est.py CNF K DEPTH PROBES CONFLICTS SEED CADICAL OUTDIR
Random probes into a splitting tree for a colouring CNF (variable (n-1)*K+k+1 = "n has colour k").
A node fixes the colour of one more number: the number with the fewest colours left after unit
propagation (ties: most clauses). Children = colours that unit propagation does not refute.
Each probe walks DEPTH levels choosing a child at random, multiplies the numbers of children
(Knuth's estimate of the number of leaves), then runs CaDiCaL on the leaf with a conflict limit.
One line per probe: depth reached, weight, result, conflicts, seconds, the numbers fixed."""
import sys, random, subprocess, time, os, re, json
from pysat.solvers import Glucose4
cnf, K, D, P, L, seed, cad, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7], sys.argv[8]
random.seed(seed); os.makedirs(out, exist_ok=True)
lines = open(cnf).read().split("\n")
head = lines[0].split(); nv, nc = int(head[2]), int(head[3]); body = "\n".join(l for l in lines[1:] if l)
N = nv // K
deg = [0] * (N + 1); g = Glucose4()
for l in lines[1:]:
    if not l: continue
    c = [int(t) for t in l.split()[:-1]]; g.add_clause(c)
    for v in c: deg[(abs(v) - 1) // K + 1] += 1
var = lambda n, k: (n - 1) * K + k + 1
PREFIX = json.loads(os.environ.get("PREFIX", "[]"))   # start every probe below this cube
for p in range(P):
    cube, w, dead = list(PREFIX), 1, False
    for d in range(len(PREFIX), D):
        ok, imp = g.propagate(assumptions=cube)
        assert ok
        val = {abs(x): x > 0 for x in imp}
        best = None
        for n in range(1, N + 1):
            if any(val.get(var(n, k)) for k in range(K)): continue
            dom = [k for k in range(K) if val.get(var(n, k)) is not False]
            key = (len(dom), -deg[n])
            if best is None or key < best[0]: best = (key, n, dom)
        if best is None: break
        _, n, dom = best
        ch = [k for k in dom if g.propagate(assumptions=cube + [var(n, k)])[0]]
        if not ch: dead = True; break
        w *= len(ch); cube.append(var(n, random.choice(ch)))
    nums = [((v - 1) // K + 1, (v - 1) % K) for v in cube]
    if dead:
        print("probe", seed, p, "depth", len(cube), "weight", 0, "REFUTED_BY_UP 0 0.0", nums, flush=True); continue
    f = os.path.join(out, "leaf_%d_%d.cnf" % (seed, p))
    with open(f, "w") as h:
        h.write("p cnf %d %d\n%s\n%s" % (nv, nc + len(cube), body, "".join("%d 0\n" % v for v in cube)))
    t0 = time.time()
    r = subprocess.run([cad, "-c", str(L), f], capture_output=True, text=True)
    dt = time.time() - t0
    res = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "UNKNOWN")
    m = re.search(r"c conflicts:\s+(\d+)", r.stdout); conf = int(m.group(1)) if m else -1
    if res == "SAT":
        open(os.path.join(out, "model_%d_%d.txt" % (seed, p)), "w").write("\n".join(l for l in r.stdout.split("\n") if l.startswith("v")))
    os.remove(f)
    print("probe", seed, p, "depth", len(cube), "weight", w, res, conf, "%.1f" % dt, nums, flush=True)
