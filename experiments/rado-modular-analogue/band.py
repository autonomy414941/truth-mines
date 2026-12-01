"""band.py P SAMPLES CONFLICTS SEED CADICAL: for random admissible triples (1, b, c) mod P, the range of the
least number of colours: K is refuted (UNSAT), coloured (SAT) or left open (conflict limit) for K = 3, 4, ...
One line per triple: "p b c | K:status ..." and the band [largest refuted + 1, smallest coloured]."""
import sys, random, subprocess, os, tempfile
P, NS, L, seed, CAD = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
random.seed(seed * 1000003 + P)
def cnf(b, c, K):
    E = set()
    for y in range(1, P):
        for z in range(1, P):
            x = (-(b * y + c * z)) % P
            if x: E.add(frozenset((x, y, z)))
    v = lambda n, k: (n - 1) * K + k + 1; cl = []
    for n in range(1, P):
        cl.append([v(n, k) for k in range(K)])
        for k in range(1, K): cl.append([-v(n, k)] + [v(i, k - 1) for i in range(1, n)])
    for e in E:
        for k in range(K): cl.append([-v(n, k) for n in e])
    return "p cnf %d %d\n" % ((P - 1) * K, len(cl)) + "".join(" ".join(map(str, c_)) + " 0\n" for c_ in cl)
done = 0
while done < NS:
    b, c = random.randrange(1, P), random.randrange(1, P)
    if (1 + b) % P == 0 or (1 + c) % P == 0 or (b + c) % P == 0 or (1 + b + c) % P == 0: continue
    done += 1; res = {}; lo, hi = 1, None
    for K in range(3, 16):
        f = tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, dir=os.environ.get("CNC_TMP", "/dev/shm")); f.write(cnf(b, c, K)); f.close()
        r = subprocess.run([CAD, "-q", "-c", str(L), f.name], capture_output=True, text=True); os.remove(f.name)
        res[K] = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "?")
        if res[K] == "UNSAT": lo = K + 1
        if res[K] == "SAT": hi = K; break
    print("p", P, "b", b, "c", c, "|", " ".join("%d:%s" % kv for kv in res.items()), "| band", [lo, hi], flush=True)
