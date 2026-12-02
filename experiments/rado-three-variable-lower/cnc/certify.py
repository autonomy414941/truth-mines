"""certify.py CNF LEAVES OUT.jsonl WORKERS CADICAL LRATCHECK
For each cube of LEAVES (literals then 0 on a line): CaDiCaL solves CNF + cube and streams an LRAT
proof to lrat-check through a pipe. A line {"cube": [...], "verified": true, ...} is appended to OUT
when CaDiCaL answers UNSATISFIABLE and lrat-check prints "c VERIFIED" and exits with status 0.
Cubes already verified in OUT are skipped, so the program can be stopped and restarted."""
import sys, os, json, time, subprocess, multiprocessing as mp
cnf, leavesf, outf, W, CAD, LRAT = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], sys.argv[6]
TMP = os.environ.get("CNC_TMP", "/dev/shm")
def init():
    global nv, nc, body
    lines = open(cnf).read().split("\n"); nv, nc = int(lines[0].split()[2]), int(lines[0].split()[3])
    body = "\n".join(l for l in lines[1:] if l)
def one(cube):
    base = os.path.join(TMP, "cert_%d" % os.getpid()); f, fifo = base + ".cnf", base + ".lrat"
    with open(f, "w") as h:
        h.write("p cnf %d %d\n%s\n%s" % (nv, nc + len(cube), body, "".join("%d 0\n" % v for v in cube)))
    if os.path.exists(fifo): os.remove(fifo)
    os.mkfifo(fifo); t0 = time.time()
    chk = subprocess.Popen([LRAT, f, fifo], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    sol = subprocess.Popen([CAD, "--lrat=true", "--binary=false", "-q", f, fifo], stdout=subprocess.DEVNULL)
    sol.wait(); out = chk.communicate()[0]
    os.remove(f); os.remove(fifo)
    return {"cube": cube, "verified": sol.returncode == 20 and chk.returncode == 0 and "c VERIFIED" in out, "solver": sol.returncode, "sec": round(time.time() - t0, 1)}
if __name__ == "__main__":
    done = set()
    if os.path.exists(outf):
        for l in open(outf):
            e = json.loads(l)
            if e["verified"]: done.add(tuple(e["cube"]))
    cubes = [c for c in ([int(t) for t in l.split()[:-1]] for l in open(leavesf) if l.strip()) if tuple(c) not in done]
    bad = 0
    with mp.Pool(W, initializer=init) as pool, open(outf, "a") as out:
        for e in pool.imap_unordered(one, cubes):
            out.write(json.dumps(e) + "\n"); out.flush(); bad += not e["verified"]
    print("leaves", len(cubes) + len(done), "verified before", len(done), "verified now", len(cubes) - bad, "failed", bad)
