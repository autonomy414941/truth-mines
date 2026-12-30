from starfit import *
from starproof import split, check
import json, lzma
from scipy.optimize import linprog


def factors(H, scale, cut):
    K = []
    for j, h in enumerate(H):
        b, w = np.linalg.eigh(h)
        Z = [
            np.rint(scale * w[:, i] * np.sqrt(t)).astype(np.int64).tolist()
            for i, t in enumerate(b)
            if t > cut
        ]
        if Z:
            K.append([j, Z])
    return K


def recover(pr, v, scale):
    c, e, g, m, b = pr
    C = np.array([x / scale**2 for x in v[1:]])
    n = len(b) - 1

    def rhs(F):
        return np.array([r.get(0, 0) for r in F], dtype=float)

    z = linprog(
        C,
        matrix(g, n),
        rhs(g),
        matrix(e, n),
        rhs(e),
        bounds=b[1:],
        options={"dual_feasibility_tolerance": 1e-9, "primal_feasibility_tolerance": 1e-9},
    )
    if not z.success:
        raise ArithmeticError(z.message)
    return -np.r_[z.eqlin.marginals, z.ineqlin.marginals]


def compress(pr, y, H, scale=10**8, cut=5e-8, refit=True):
    K = factors(H, scale, cut)
    if refit:
        y = recover(pr, split(pr, [scale, [], K]), scale)
    L = [
        [i, round(float(x) * scale**2)]
        for i, x in enumerate(y)
        if (x > 0 or (x != 0 and i < len(pr[1])))
    ]
    data = [scale, L, K]
    lb = check(pr, data)
    pack = lzma.compress(json.dumps(data, separators=(",", ":")).encode())
    log("lb", float(lb), str(lb), "bytes", len(pack), len(K), sum(len(a) for _, a in K))
    return lb, pack


def compute(args):
    par = tuple(map(int, args.split(",")))
    mod, pr, y, H, ans = run(*par)
    lb, pack = compress(pr, y, H)
    open("sd_" + args + ".xz", "wb").write(pack)
    return lb


if __name__ == "__main__":
    for s in sys.argv[1:]:
        compute(s)
