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


def main():
    green, d, k, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    job, njobs = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
    tb = Taboo(load_green(green), d)
    with open(out, "w") as f:
        todo = pairs(d, k)
        for key in todo[job * len(todo) // njobs:(job + 1) * len(todo) // njobs]:
            m, x = tb.loop_weight(list(key[:-1]), key[-1]).upper().man_exp()
            shift = x + 64
            n = m << shift if shift >= 0 else -((-m) >> -shift)  # ceil(m * 2^shift)
            f.write(f"{fmt(key[:-1])} {fmt(key[-1:])} {n}*2^-64\n")


if __name__ == "__main__":
    main()
