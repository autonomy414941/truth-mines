"""Fine logarithmic colourings: colour(n) = F(floor(log_R n) mod M), R close to 1, M large.
The total period Lambda = R^M is scanned on a geometric grid. Search with floats (superset of
cell triples), then verify the hit exactly with check_cert.real_realised.
Usage: rfine.py PROCS OUT triples...   (or @file)
"""
import sys, json, math, time, multiprocessing as mp
from fractions import Fraction
import qsys
import check_cert as chk

K = 4
MS = (5, 6, 7, 8, 10, 12, 16, 20, 24, 32, 48)


def cells_float(a, b, c, R, M):
    lr = math.log(R)
    eps = 1e-9
    Dmax = int(math.ceil(math.log(1e13 * max(a / b, b / a, 2)) / lr)) + M + 2
    out = set()
    for D in range(-Dmax, Dmax + 1):
        lg = math.log((a + b * R ** D) / c) / lr
        es = {math.floor(lg - eps), math.floor(lg + eps)}
        for e in es:
            for i in range(M):
                out.add((i, (i + D) % M, (i + e) % M))
                out.add((i, (i + D) % M, (i + e + 1) % M))
    return out


def run(t):
    a, b, c = t
    t0 = time.time()
    tried = 0
    for M in MS:
        lam = 1.5
        while lam < 600:
            lam *= 1.02
            R = Fraction(round(lam ** (1.0 / M) * 2000), 2000)
            if R <= 1:
                continue
            tried += 1
            T = cells_float(a, b, c, float(R), M)
            if any(x == y == z for x, y, z in T):
                continue
            col = qsys.colour([tuple(sorted(set(tr))) for tr in T], K, 100000)
            if isinstance(col, dict):
                # exact verification
                _, TE = chk.real_realised(a, b, c, R, M)
                full = [col.get(i, 0) for i in range(M)]
                if any(full[x] == full[y] == full[z] for x, y, z in TE):
                    continue
                return {"abc": [a, b, c], "systems": [["r", R.numerator, R.denominator, 1, M]], "col": full,
                        "lambda": round(float(R) ** M, 4), "tried": tried, "secs": round(time.time() - t0, 1)}
    return {"abc": [a, b, c], "systems": None, "tried": tried, "secs": round(time.time() - t0, 1), "mode": "rfine"}


if __name__ == "__main__":
    procs, outf = int(sys.argv[1]), sys.argv[2]
    todo = []
    for arg in sys.argv[3:]:
        if arg.startswith("@"):
            todo += [tuple(map(int, l.split(","))) for l in open(arg[1:]).read().split()]
        else:
            todo.append(tuple(map(int, arg.split(","))))
    with mp.Pool(procs) as pool, open(outf, "a") as f:
        for res in pool.imap_unordered(run, todo, chunksize=1):
            f.write(json.dumps(res) + "\n"); f.flush()
            print(res["abc"], res["systems"], res.get("col"), res.get("lambda"), res["tried"], res["secs"], flush=True)
    print("done", flush=True)
