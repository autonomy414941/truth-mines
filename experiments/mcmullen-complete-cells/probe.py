"""probe.py CNF NSPLIT CONFLICTS PROBES SEED CADICAL LOOK [MINDEPTH]

Random probes into the splitting tree of look, to estimate the cost of cube and conquer.
At a node (a cube) a fresh solver gets CONFLICTS conflicts (not above depth MINDEPTH, default 0);
if that does not decide it, look names the split variable and the literals the cube forces, and
the probe follows a random child. A probe that ends at depth d counts 2^d leaves; the mean over
probes estimates the number of leaves, and (mean of 2^d * seconds at the leaf) the solver time
of the leaves. A leaf that unit propagation closes costs no solver time. A leaf with no split
variable left that the solver does not decide within the limit is counted as undecided; with
such leaves the tree does not prove anything at this limit. A few probes give a rough estimate:
the mean is dominated by the deepest probe.
"""
import os
import random
import subprocess
import sys
import time


def main():
    path, nsplit, limit, probes, seed, cadical, look = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6], sys.argv[7]
    mindepth = int(sys.argv[8]) if len(sys.argv) > 8 else 0
    rng = random.Random(seed)
    body = "/dev/shm/probe_%d.body" % os.getpid()
    nv = ncl = 0
    with open(path) as src, open(body, "w") as dst:
        for line in src:
            if line.startswith("p"):
                nv, ncl = int(line.split()[2]), int(line.split()[3])
            elif not line.startswith("c"):
                dst.write(line)
    lk = subprocess.Popen([look, path, str(nsplit)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def ask(cube):
        lk.stdin.write(" ".join(map(str, cube)) + " 0\n")
        lk.stdin.flush()
        return lk.stdout.readline().split()

    def solve(cube):
        head = "p cnf %d %d\n%s" % (nv, ncl + len(cube), "".join("%d 0\n" % l for l in cube))
        cat = subprocess.Popen(["cat", "-", body], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        sol = subprocess.Popen([cadical, "-q", "-c", str(limit)], stdin=cat.stdout, stdout=subprocess.PIPE, text=True)
        cat.stdout.close()
        cat.stdin.write(head.encode())
        cat.stdin.close()
        out = sol.communicate()[0]
        cat.wait()
        return True if "s SATISFIABLE" in out else False if "s UNSATISFIABLE" in out else None

    leaves = cost = 0.0
    undecided = 0
    try:
        for p in range(probes):
            cube, depth, t1, how, last = [], 0, time.time(), "", 0.0
            while True:
                a = ask(cube)
                if a[0] == "U":
                    how, last = "propagation", 0.0
                    break
                cube = cube + [int(w) for w in a[2 if a[0] == "S" else 1:-1]]
                if depth >= mindepth or a[0] == "N":
                    t2 = time.time()
                    r = solve(cube)
                    last = time.time() - t2
                    if r is True:
                        print("SATISFIABLE", cube, flush=True)
                        return
                    if r is False:
                        how = "solver"
                        break
                if a[0] == "N":
                    how, undecided = "nothing (no split variable is left and the solver reached its limit)", undecided + 1
                    break
                v = int(a[1])
                cube = cube + [v if rng.random() < 0.5 else -v]
                depth += 1
            leaves += 2.0 ** depth
            cost += 2.0 ** depth * last
            print("probe %d: depth %d, cube length %d, closed by %s, %.0f s (leaf %.1f s); leaves %.3g, solver hours %.3g, undecided leaves %d" % (p + 1, depth, len(cube), how, time.time() - t1, last, leaves / (p + 1), cost / (p + 1) / 3600, undecided), flush=True)
    finally:
        os.remove(body)
        lk.kill()


main()
