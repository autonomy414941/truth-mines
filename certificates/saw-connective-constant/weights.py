"""Rigorous upper bounds for the loop weights w(A, e) at z = 1/(2d - 1) on Z^d.

For a finite set A of sites with 0 not in A, and a neighbour e of 0 with e not in A, w(A, e) is
the generating function, at z = 1/(2d - 1), of the non-backtracking loops at 0 that avoid A and
whose last step does not come from e (Hara, Slade and Sokal 1993, C~_2^{A,e}(0, 0; z), (2.16),
(2.40)).  On the graph Z^d minus A the non-backtracking two-point function is (1 - z^2) R_A, where
    R_A = ((1 + (2d - 1) z^2) I - z Adj - z^2 Delta)^{-1}  on Z^d minus A,
and Delta(v) is the number of neighbours of v in A (README, "Loop weights").  Hence
    w(A, e) = R_A(0, 0) - z R_A(0, e).
R_A is computed from the simple random walk Green function G at 1/(2d): the full-lattice
inverse is G(u - v) / (1 + (2d - 1) z^2); a Schur complement removes the sites of A, and the
Woodbury identity adds the diagonal term -z^2 Delta, which lives on the neighbours of A.  All
arithmetic is in Arb balls.

    python3 weights.py GREEN.json D K OUT.txt [JOB NJOBS]
writes, for every canonical state (a k-step self-avoiding path p_1, ..., p_k ending next to 0,
see verify.py) and every unit vector e outside it, one line "P e N*2^-64" for the canonical form
(P, e) of the pair, where N*2^-64 is an upper bound for w({p_1, ..., p_k}, e).  With JOB and
NJOBS it handles only block JOB of NJOBS equal blocks of the sorted list, so concatenating the
outputs of jobs 0, ..., NJOBS - 1 in order gives the output of one run.
"""
import json
import lzma
import sys

from flint import arb, arb_mat, ctx

from verify import canon, fmt, states, units

ctx.prec = 128


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def dyadic(s):
    m, e = s.split("*2^")
    return arb(int(m)) * arb(2) ** int(e)


def load_green(path):
    table = {}
    for key, (lo, hi) in json.load(open(path)).items():
        table[tuple(map(int, key.split(",")))] = dyadic(lo).union(dyadic(hi))
    return table


class Taboo:
    def __init__(self, green, d):
        self.green, self.d = green, d
        self.z = arb(1) / (2 * d - 1)
        self.scale = 1 / (1 + (2 * d - 1) * self.z * self.z)
        self.units = units(d)

    def kinv(self, u, v):
        return self.green[tuple(sorted((abs(a - b) for a, b in zip(u, v)), reverse=True))] * self.scale

    def block(self, P, R):
        return arb_mat([[self.kinv(p, r) for r in R] for p in P])

    def resolvent(self, A, pts):
        """R_A restricted to pts (sites outside A), as (matrix, index)."""
        A = set(A)
        N = sorted({add(a, e) for a in A for e in self.units} - A)
        need = sorted(set(pts) | set(N))
        Al = sorted(A)
        # inverse of (1 + (2d - 1) z^2) I - z Adj on Z^d minus A: Schur complement of the full inverse
        R = self.block(need, need) - self.block(need, Al) * self.block(Al, Al).solve(self.block(Al, need))
        idx = {p: i for i, p in enumerate(need)}
        # Woodbury for the extra diagonal -z^2 Delta, supported on N
        delta = [sum(1 for e in self.units if add(p, e) in A) for p in N]
        n, z2 = len(N), self.z * self.z
        core = arb_mat([[(1 / (z2 * delta[i]) if i == j else arb(0)) - R[idx[N[i]], idx[N[j]]]
                         for j in range(n)] for i in range(n)])
        RN = arb_mat([[R[idx[p], idx[N[j]]] for j in range(n)] for p in pts])
        NR = arb_mat([[R[idx[N[i]], idx[p]] for p in pts] for i in range(n)])
        RP = arb_mat([[R[idx[p], idx[r]] for r in pts] for p in pts])
        return RP + RN * core.solve(NR), {p: i for i, p in enumerate(pts)}

    def loop_weight(self, A, e):
        origin = (0,) * self.d
        R, idx = self.resolvent(A, [origin, e])
        return R[idx[origin], idx[origin]] - self.z * R[idx[origin], idx[e]]


def pairs(d, k):
    """Canonical (P, e) for every canonical state P and unit vector e outside it, sorted."""
    keys = set()
    for s in states(d, k):
        for e in units(d):
            if e not in s:
                keys.add(canon(s + (e,)))
    return sorted(keys)


def ceil_dyadic_64(w_upper):
    m, x = w_upper.man_exp()
    shift = x + 64
    return m << shift if shift >= 0 else -((-m) >> -shift)  # ceil(m * 2^shift)


def spot_check(green_path, d, weights_path, count=16):
    tb = Taboo(load_green(green_path), d)
    opener = lzma.open if str(weights_path).endswith(".xz") else open
    with opener(weights_path, "rt", encoding="utf-8") as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    total = len(lines)
    if total == 0:
        print("FAILED: empty weights file")
        sys.exit(1)
    step_count = min(count, total)
    if step_count == 1:
        idxs = [0]
    else:
        idxs = sorted({0, total - 1} | {int(i * (total - 1) / (step_count - 1)) for i in range(step_count)})
    for idx in idxs:
        parts = lines[idx].split()
        if len(parts) != 3:
            print(f"FAILED: malformed weight line at index {idx}")
            sys.exit(1)
        p_str, e_str, val_str = parts
        pts = [tuple(map(int, x.split(","))) for x in p_str.split(";")]
        e = tuple(map(int, e_str.split(",")))
        num_s, exp_s = val_str.split("*2^")
        if exp_s != "-64":
            print(f"FAILED: unexpected exponent {exp_s} at index {idx}")
            sys.exit(1)
        stored = int(num_s)
        req = ceil_dyadic_64(tb.loop_weight(pts, e).upper())
        if stored < req:
            print(f"FAILED: weight upper bound violated at index {idx}: stored {stored} < required {req}")
            sys.exit(1)
    print(f"OK: spot-checked {len(idxs)}/{total} loop-weight upper bounds from {green_path}")


def main():
    if len(sys.argv) >= 5 and sys.argv[1] == "--spot-check":
        count = int(sys.argv[5]) if len(sys.argv) > 5 else 16
        spot_check(sys.argv[2], int(sys.argv[3]), sys.argv[4], count)
        return
    green, d, k, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    job, njobs = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
    tb = Taboo(load_green(green), d)
    with open(out, "w") as f:
        todo = pairs(d, k)
        for key in todo[job * len(todo) // njobs:(job + 1) * len(todo) // njobs]:
            n = ceil_dyadic_64(tb.loop_weight(list(key[:-1]), key[-1]).upper())
            f.write(f"{fmt(key[:-1])} {fmt(key[-1:])} {n}*2^-64\n")


if __name__ == "__main__":
    main()
