"""Rigorous upper bounds for the loop weights w(A, e) at z = 1/5.

For a finite set A of sites with 0 not in A, and a neighbour e of 0 with e not in A, w(A, e) is
the generating function, at z = 1/5, of the non-backtracking loops at 0 that avoid A and whose
last step does not come from e (Hara, Slade and Sokal 1993, C~_2^{A,e}(0, 0; z), (2.16), (2.40)).
On the graph Z^3 minus A the non-backtracking two-point function is (1 - z^2) R_A, where
    R_A = ((1 + 5 z^2) I - z Adj - z^2 Delta)^{-1}  on Z^3 minus A,
and Delta(v) is the number of neighbours of v in A (README, "Loop weights").  Hence
    w(A, e) = R_A(0, 0) - z R_A(0, e).
R_A is computed from the simple random walk Green function G at 1/6: the full-lattice inverse is
G(u - v) / (1 + 5 z^2); a Schur complement removes the sites of A, and the Woodbury identity adds
the diagonal term -z^2 Delta, which lives on the neighbours of A.  All arithmetic is in Arb balls.

    python3 weights.py GREEN.json K OUT.txt [JOB NJOBS]
writes, for every k-site taboo set A (the range of a (k-1)-step self-avoiding walk that
starts at a neighbour of 0 and avoids 0) and every neighbour e of 0 outside A, up to the 48
lattice symmetries, one line "A e N*2^-64" where N*2^-64 is an upper bound for w(A, e).
With JOB and NJOBS it handles only block JOB of NJOBS equal blocks of the sorted list, so
concatenating the outputs of jobs 0, ..., NJOBS - 1 in order gives the output of one run.
"""
import itertools
import json
import sys

from flint import arb, arb_mat, ctx

ctx.prec = 128
Z = arb(1) / 5
UNIT = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
O = (0, 0, 0)
GROUP = [(p, s) for p in itertools.permutations(range(3)) for s in itertools.product((1, -1), repeat=3)]


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def act(g, p):
    perm, sg = g
    return tuple(sg[i] * p[perm[i]] for i in range(3))


def canon(A, e):
    return min((tuple(sorted(act(g, a) for a in A)), act(g, e)) for g in GROUP)


def dyadic(s):
    m, e = s.split("*2^")
    return arb(int(m)) * arb(2) ** int(e)


def load_green(path):
    table = {}
    for key, (lo, hi) in json.load(open(path)).items():
        table[tuple(map(int, key.split(",")))] = dyadic(lo).union(dyadic(hi))
    return table


class Taboo:
    def __init__(self, green):
        self.green = green
        self.scale = 1 / (1 + 5 * Z * Z)

    def kinv(self, u, v):
        d = tuple(sorted(map(abs, sub(u, v)), reverse=True))
        return self.green[d] * self.scale

    def block(self, P, R):
        return arb_mat([[self.kinv(p, r) for r in R] for p in P])

    def resolvent(self, A, pts):
        """R_A restricted to pts (sites outside A), as (matrix, index)."""
        A = set(A)
        N = sorted({add(a, e) for a in A for e in UNIT} - A)
        need = sorted(set(pts) | set(N))
        Al = sorted(A)
        # inverse of (1 + 5 z^2) I - z Adj on Z^3 minus A: Schur complement of the full inverse
        R = self.block(need, need) - self.block(need, Al) * self.block(Al, Al).solve(self.block(Al, need))
        idx = {p: i for i, p in enumerate(need)}
        # Woodbury for the extra diagonal -z^2 Delta, supported on N
        delta = [sum(1 for e in UNIT if add(p, e) in A) for p in N]
        n = len(N)
        core = arb_mat([[(1 / (Z * Z * delta[i]) if i == j else arb(0)) - R[idx[N[i]], idx[N[j]]]
                         for j in range(n)] for i in range(n)])
        RN = arb_mat([[R[idx[p], idx[N[j]]] for j in range(n)] for p in pts])
        NR = arb_mat([[R[idx[N[i]], idx[p]] for p in pts] for i in range(n)])
        RP = arb_mat([[R[idx[p], idx[r]] for r in pts] for p in pts])
        return RP + RN * core.solve(NR), {p: i for i, p in enumerate(pts)}

    def loop_weight(self, A, e):
        R, idx = self.resolvent(A, [O, e])
        return R[idx[O], idx[O]] - Z * R[idx[O], idx[e]]


def taboo_sets(k):
    """Canonical (A, e) for every k-site set A traced by a (k-1)-step SAW from a neighbour of 0."""
    keys = set()

    def rec(path):
        if len(path) == k:
            for e in UNIT:
                if e not in path:
                    keys.add(canon(path, e))
            return
        for e in UNIT:
            p = add(path[-1], e)
            if p != O and p not in path:
                rec(path + [p])

    rec([(1, 0, 0)])
    return sorted(keys)


def fmt(p):
    return ",".join(map(str, p))


def main():
    green, k, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    job, njobs = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
    tb = Taboo(load_green(green))
    with open(out, "w") as f:
        pairs = taboo_sets(k)
        for A, e in pairs[job * len(pairs) // njobs:(job + 1) * len(pairs) // njobs]:
            m, x = tb.loop_weight(list(A), e).upper().man_exp()
            shift = x + 64
            n = m << shift if shift >= 0 else -((-m) >> -shift)  # ceil(m * 2^shift)
            f.write(f"{';'.join(fmt(a) for a in A)} {fmt(e)} {n}*2^-64\n")


if __name__ == "__main__":
    main()
