"""Optional conic search. All proof arithmetic in starproof.py."""

from boxstar import *
import numpy as np
import clarabel
from scipy.sparse import coo_matrix
from time import monotonic
import sys

t0 = monotonic()


def log(*args):
    print(round(monotonic() - t0, 2), *args, flush=True)


def matrix(rows, N):
    data = [(i, j - 1, -float(z)) for i, f in enumerate(rows) for j, z in f.items() if j and z]
    return coo_matrix(
        ([z[2] for z in data], ([z[0] for z in data], [z[1] for z in data])), shape=(len(rows), N)
    ).tocsc()


def cost(f, N):
    return np.array([f.get(i, 0) for i in range(1, N + 1)], dtype=float)


def solve(c, e, g, p, bounds, tol=1e-8):
    N = len(bounds) - 1
    cones = [clarabel.ZeroConeT(len(e)), clarabel.NonnegativeConeT(len(g))]
    rows = e + g
    off = len(rows)
    scales = [1.0 / max(1, max(abs(z) for z in f.values())) for f in rows]
    for G in p:
        cones.append(clarabel.PSDTriangleConeT(len(G)))
        w = max(1, max((abs(u) for row in G for x in row for u in x.values()), default=1))
        for i, row in enumerate(G):
            for j, x in enumerate(row[: i + 1]):
                rows.append(x)
                scales.append((1 if i == j else 2**0.5) / w)
    A = matrix(rows, N)
    b = np.array([f.get(0, 0) for f in rows])
    scales = np.array(scales)
    info = clarabel.DefaultSettings()
    info.tol_feas = info.tol_gap_rel = info.tol_gap_abs = tol
    info.max_threads = 1
    info.verbose = False
    ans = clarabel.DefaultSolver(
        coo_matrix((N, N)).tocsc(),
        cost(c, N),
        A.multiply(scales[:, None]).tocsc(),
        b * scales,
        cones,
        info,
    ).solve()
    log(ans.status, ans.obj_val, ans.obj_val_dual, ans.solve_time, ans.r_dual)
    y = np.array(ans.z) * scales
    blocks = []
    for G in p:
        n = len(G)
        H = np.empty((n, n))
        for i in range(n):
            for j in range(i + 1):
                H[i, j] = H[j, i] = y[off] / (1 if i == j else 2)
                off += 1
        blocks.append(H)
    return y[: len(e) + len(g)], blocks, ans


def run(*args):
    mod = Program().setup(*args)
    pr = mod.package()
    c, e, g, p, v = pr
    log(args, len(c), len(e), len(g), len(p), len(v))
    y, H, ans = solve(*pr)
    X = np.array(ans.x)
    print("s", [(t[1][0], round(X[i - 1], 4)) for t, i in mod.keys.items() if t[0] == "s"][:6])
    return mod, pr, y, H, ans


if __name__ == "__main__":
    for a in sys.argv[1:]:
        run(*map(int, a.split(",")))
