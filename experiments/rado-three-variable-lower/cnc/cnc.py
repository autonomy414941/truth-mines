"""cnc.py CNF K DIR WORKERS CONFLICTS DEPTH0 CADICAL
Adaptive cube-and-conquer for a colouring CNF (variable (n-1)*K+k+1 = "n has colour k").

A cube is a list of positive literals "n has colour k". The children of a cube fix one more
number n: the number with the fewest colours left after unit propagation (ties: most clauses,
then smallest n); there is one child for each colour of n that unit propagation does not refute.
Every colouring that satisfies the cube gives n some colour, and a colour refuted by unit
propagation cannot be that colour, so the children cover the cube.

A cube of depth below DEPTH0 is split at once. Any other cube is given to CaDiCaL with a
conflict limit; if the limit is reached the cube is split and its children are queued.

State is the append-only file DIR/log.jsonl, one event per line:
  {"cube": [...], "ev": "unsat" | "sat" | "split" | "dead", ...}
A "split" event names the number n that was fixed and lists the children that were kept.
"dead" = unit propagation refutes the cube. On restart the log is replayed and work resumes.
The run stops at the first "sat" (the model is saved in DIR/model.txt)."""
import sys, os, json, time, subprocess, re, hashlib, heapq, multiprocessing as mp

cnf, K, D, W, L, D0, CAD = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
TMP = os.environ.get("CNC_TMP", "/dev/shm"); PARTS = os.environ.get("CNC_PARTS", "")
var = lambda n, k: (n - 1) * K + k + 1

def load():
    from pysat.solvers import Glucose4
    lines = open(cnf).read().split("\n")
    nv, nc = int(lines[0].split()[2]), int(lines[0].split()[3])
    N = nv // K; deg = [0] * (N + 1); g = Glucose4()
    for l in lines[1:]:
        if not l: continue
        c = [int(t) for t in l.split()[:-1]]; g.add_clause(c)
        for v in c: deg[(abs(v) - 1) // K + 1] += 1
    body = "\n".join(l for l in lines[1:] if l)
    return g, N, nv, nc, deg, body

def children(g, N, deg, cube):
    ok, imp = g.propagate(assumptions=cube)
    if not ok: return None
    val = {abs(x): x > 0 for x in imp}
    best = None
    for n in range(1, N + 1):
        if any(val.get(var(n, k)) for k in range(K)): continue
        dom = [k for k in range(K) if val.get(var(n, k)) is not False]
        key = (len(dom), -deg[n], n)
        if best is None or key < best[0]: best = (key, n, dom)
    if best is None: return 0, []
    _, n, dom = best
    return n, [cube + [var(n, k)] for k in dom if g.propagate(assumptions=cube + [var(n, k)])[0]]

def worker(q, out, wid):
    g, N, nv, nc, deg, body = load()
    f = os.path.join(TMP, "cnc_%d_%d.cnf" % (os.getpid(), wid))
    while True:
        cube = q.get()
        if cube is None: break
        if len(cube) < D0:
            ch = children(g, N, deg, cube)
            out.put({"cube": cube, "ev": "dead"} if ch is None else {"cube": cube, "ev": "split", "n": ch[0], "children": ch[1]})
            continue
        with open(f, "w") as h:
            h.write("p cnf %d %d\n%s\n%s" % (nv, nc + len(cube), body, "".join("%d 0\n" % v for v in cube)))
        t0 = time.time()
        r = subprocess.run([CAD, "-c", str(L), f], capture_output=True, text=True)
        dt = round(time.time() - t0, 1)
        m = re.search(r"c conflicts:\s+(\d+)", r.stdout); conf = int(m.group(1)) if m else -1
        if r.returncode == 20:
            out.put({"cube": cube, "ev": "unsat", "conflicts": conf, "sec": dt})
        elif r.returncode == 10:
            model = " ".join(l[2:] for l in r.stdout.split("\n") if l.startswith("v "))
            out.put({"cube": cube, "ev": "sat", "conflicts": conf, "sec": dt, "model": model})
        else:
            ch = children(g, N, deg, cube)
            if ch is None: out.put({"cube": cube, "ev": "dead"})
            else: out.put({"cube": cube, "ev": "split", "n": ch[0], "children": ch[1], "conflicts": conf, "sec": dt})
    try: os.remove(f)
    except OSError: pass

def main():
    os.makedirs(D, exist_ok=True); logf = os.path.join(D, "log.jsonl")
    done, pending = set(), {}
    if os.path.exists(logf):
        for line in open(logf):
            e = json.loads(line); t = tuple(e["cube"]); done.add(t); pending.pop(t, None)
            if e["ev"] == "sat": print("already SAT"); return
            for c in e.get("children", []):
                if tuple(c) not in done: pending[tuple(c)] = c
    else:
        pending[()] = []
    q, out = mp.Queue(), mp.Queue()
    ps = [mp.Process(target=worker, args=(q, out, i)) for i in range(W)]
    for p in ps: p.start()
    # Cubes shallower than DEPTH0 are split first. The subtrees below the cubes of depth DEPTH0 are then
    # taken in a fixed pseudo-random order, each one deepest first, so that at any time the closed part
    # of the tree is a random sample of those subtrees and "CPU spent / share closed" projects the total.
    def key(c):
        if len(c) < D0: return (0, "", len(c))
        return (1, hashlib.sha1(repr(c[:D0]).encode()).hexdigest(), -len(c))
    # CNC_PARTS="0,1,2,3/16": this run takes only the subtrees whose hash falls in the listed sixteenths,
    # so that several machines can share one tree without overlap.
    parts, mod = (set(map(int, PARTS.split("/")[0].split(","))), int(PARTS.split("/")[1])) if PARTS else (None, 1)
    def mine(c):
        return len(c) < D0 or parts is None or int(key(c)[1], 16) % mod in parts
    todo = [(key(c), c) for c in pending.values() if mine(c)]; heapq.heapify(todo); running = 0
    log = open(logf, "a")
    def feed():
        nonlocal running
        while todo and running < 2 * W:
            q.put(heapq.heappop(todo)[1]); running += 1
    feed()
    while running:
        e = out.get(); running -= 1
        if e["ev"] == "sat":
            open(os.path.join(D, "model.txt"), "w").write(e.pop("model") + "\n")
        log.write(json.dumps(e) + "\n"); log.flush()
        if e["ev"] == "sat":
            for p in ps: p.terminate()
            print("SAT"); return
        for c in e.get("children", []):
            if mine(c): heapq.heappush(todo, (key(c), c))
        feed()
    for _ in ps: q.put(None)
    for p in ps: p.join()
    print("ALL CUBES OF THIS RUN CLOSED")

if __name__ == "__main__": main()
